[CmdletBinding()]
param(
    [switch]$Fresh,
    [switch]$Kernels
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$threads = $env:LEAN_NUM_THREADS
$gitCount = $env:GIT_CONFIG_COUNT
$gitKey = $env:GIT_CONFIG_KEY_0
$gitValue = $env:GIT_CONFIG_VALUE_0
Push-Location -LiteralPath $PSScriptRoot

function Assert-PathMixingExit([string]$step) {
    if ($LASTEXITCODE -ne 0) { throw "$step failed (exit $LASTEXITCODE)" }
}

try {
    if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
        throw 'Lake missing. Install elan with Lean 4.37.0-rc2 or add its bin directory to PATH.'
    }
    if (-not $threads) { $env:LEAN_NUM_THREADS = '4' }
    if (-not $gitCount) {
        $env:GIT_CONFIG_COUNT = '1'
        $env:GIT_CONFIG_KEY_0 = 'core.autocrlf'
        $env:GIT_CONFIG_VALUE_0 = 'false'
    }
    $version = & lean --version
    Assert-PathMixingExit 'lean --version'
    Write-Output $version
    if ($version -notmatch 'version 4\.37\.0-rc2,' -or
        $version -notmatch '97c12b4b3a30da846df0acb6ea9bedffa21428ea') {
        throw 'Expected the official Lean 4.37.0-rc2 toolchain.'
    }

    $mathlib = '.lake/packages/mathlib'
    $needed = @(
        'Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic'
        'Mathlib.Analysis.Complex.IsIntegral'
        'Mathlib.Analysis.Matrix.Normed'
        'Mathlib.Analysis.Normed.Algebra.MatrixExponential'
        'Mathlib.NumberTheory.Transcendental.Lindemann.Basic'
        'Mathlib.NumberTheory.Cyclotomic.Gal'
        'Mathlib.Tactic'
    )
    $missing = $needed | Where-Object {
        $file = $_.Replace('.', '/') + '.olean'
        -not (Test-Path -LiteralPath (Join-Path $mathlib ".lake/build/lib/lean/$file"))
    }
    if ($missing) {
        & lake exe cache get @needed
        Assert-PathMixingExit 'Mathlib cache'
    }
    $rev = & git -C $mathlib rev-parse HEAD
    Assert-PathMixingExit 'Mathlib revision'
    Write-Output "Mathlib $rev"
    if ($rev -ne '0c200c9b54fe785fbaeea52be8f47c60245788bc') {
        throw 'Mathlib checkout differs from the pinned revision.'
    }
    if ($Fresh) {
        & lake clean PathMixing
        Assert-PathMixingExit 'Cleaning this project'
    }
    & lake --wfail build
    Assert-PathMixingExit 'Lake build'
    & lake env lean -DwarningAsError=true Verify.lean
    Assert-PathMixingExit 'Statement and axiom checks'
    if ($Kernels) { & (Join-Path $PSScriptRoot 'CheckExport.ps1') }
    Write-Output 'PathMixing verification passed.'
}
finally {
    Pop-Location

    $env:LEAN_NUM_THREADS = $threads
    $env:GIT_CONFIG_COUNT = $gitCount
    $env:GIT_CONFIG_KEY_0 = $gitKey
    $env:GIT_CONFIG_VALUE_0 = $gitValue
}
