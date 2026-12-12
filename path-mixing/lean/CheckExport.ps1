# Invoked by Check.ps1 -Kernels on Windows. The source and type checks
# must precede export. An export on its own does not identify a source tree.
[CmdletBinding()]
param()
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
if ([Environment]::OSVersion.Platform -ne [PlatformID]::Win32NT) {
    throw 'CheckExport.ps1 targets Windows. On Linux use leanexport and lake check --from-export with --paranoid.'
}
$prefix = & lean --print-prefix
if ($LASTEXITCODE -ne 0) { throw 'Cannot determine Lean installation.' }
$tools = Join-Path $prefix 'bin'
$folder = [IO.Directory]::CreateDirectory((Join-Path $PSScriptRoot '.lake/audit')).FullName
$exportPath = Join-Path $folder 'proof.ndjson'
$previousAbort = $env:LEAN_ABORT_ON_PANIC
try {
    $env:LEAN_ABORT_ON_PANIC = '1'
    $program = (Get-Command lake.exe -CommandType Application).Source
    $targets = @('env','leanexport','PathMixing','--',
        'PathMixing.uniform_path_mixing_bounded','PathMixing.beyond_K1')
    Write-Output 'Exporting the two theorems with their full dependency closure.'
    $errorFile = Join-Path $folder 'export.err'
    $proc = Start-Process -FilePath $program -WindowStyle Hidden -WorkingDirectory $PSScriptRoot `
        -ArgumentList $targets -RedirectStandardOutput $exportPath `
        -RedirectStandardError $errorFile -PassThru -Wait
    if ($proc.ExitCode -ne 0) {
        Get-Content -LiteralPath $errorFile
        throw "Export failed (exit $($proc.ExitCode))."
    }
    Write-Output "Export SHA256 $((Get-FileHash -LiteralPath $exportPath -Algorithm SHA256).Hash)"

    $config = Join-Path $folder 'nanoda.json'
    $json = @{
        use_stdin = $false
        export_file_path = $exportPath
        permitted_axioms = @('propext', 'Classical.choice', 'Quot.sound')
        unpermitted_axiom_hard_error = $true
        num_threads = 4
        nat_extension = $true
        string_extension = $true
    } | ConvertTo-Json -Compress
    [IO.File]::WriteAllText($config,$json,[Text.UTF8Encoding]::new($false))

    $checks = @(
        @{ tool = 'nanoda_bin'; argv = @($config) }
        @{ tool = 'con-ron'; argv = @($exportPath) }
        @{ tool = 'con-leche'; argv = @($exportPath) }
        @{ tool = 'lean4lean'; argv = @('--import',$exportPath) }
        @{ tool = 'leanchecker'; argv = @('--from-export',$exportPath) }
        @{ tool = 'leanchecker-paranoid'; argv = @('--from-export',$exportPath) }
    )
    foreach ($check in $checks) {
        $name = $check.tool
        $argv = $check.argv
        Write-Output "Running $name"
        & (Join-Path $tools "$name.exe") @argv
        if ($LASTEXITCODE -ne 0) { throw "$name failed (exit $LASTEXITCODE)." }
        Write-Output "$name OK"
    }
}
finally {
    $env:LEAN_ABORT_ON_PANIC = $previousAbort
}
