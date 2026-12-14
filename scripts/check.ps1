#Requires -Version 7.0
$ErrorActionPreference = 'Stop'
$root = Split-Path $PSScriptRoot -Parent
Push-Location $root
try {
    $modules = @(Get-ChildItem -Path Periods -Filter '*.lean' -Recurse -File | ForEach-Object {
        ([IO.Path]::GetRelativePath($root,$_.FullName) -replace '\.lean$', '') -replace '[/\\]', '.'
    })
    $imports = @(Get-Content Periods.lean | Where-Object { $_ -match '^import Periods\.' } | ForEach-Object {
        ($_ -replace '^import ', '').Trim()
    })
    $diff = Compare-Object -ReferenceObject $modules -DifferenceObject $imports -CaseSensitive
    if ($diff) { throw "Inconsistent Periods.lean imports $(($diff | Out-String))" }
    $sources = @(Get-ChildItem -Path Periods -Filter '*.lean' -File -Recurse) + @(Get-ChildItem -Path . -Filter '*.lean' -File)
    $holes = $sources | Select-String -CaseSensitive -Pattern '\b(sorry|admit|unsafe)\b|^\s*((private|protected|public)\s+)?axiom\b'
    if ($holes) { throw "Disallowed Lean sources $(($holes | Out-String))" }
    Write-Host "Verified $($modules.Count) module imports and $($sources.Count) source files"
} finally { Pop-Location }
