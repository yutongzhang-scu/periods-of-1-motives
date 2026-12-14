#Requires -Version 7.0
param([string] $Destination)
$ErrorActionPreference = 'Stop'
$root = Split-Path $PSScriptRoot -Parent
$project = 'periods-of-1-motives'
if (-not $Destination) { $Destination = Join-Path (Split-Path $root -Parent) "$project-formalization.zip" }
$Destination = [IO.Path]::GetFullPath($Destination)
if ([IO.Path]::GetExtension($Destination) -ne '.zip') { throw 'Expected a .zip destination.' }
& (Join-Path $PSScriptRoot 'check.ps1')
$files = @('.github/workflows/lean.yml','.gitignore','AxiomAudit.lean','CONTRIBUTING.md',
    'FORMALIZATION_STATUS.md','EXTERNAL_RESULTS.md','Makefile','NOTICE.md','PAPER.md','Periods.lean','README.md','README.zh-CN.md','VERIFICATION.md',
    'lake-manifest.json','lakefile.toml','lean-toolchain','scripts/check.ps1','scripts/package.ps1',
    'paper/Generalized_Periods_of_One_Motives_AMS.pdf','paper/Generalized_Periods_of_One_Motives_AMS.tex',
    'paper/LICENSE','paper/README.md')
$files += @(Get-ChildItem -LiteralPath (Join-Path $root 'Periods') -Filter '*.lean' -Recurse -File |
    ForEach-Object { [IO.Path]::GetRelativePath($root,$_.FullName).Replace('\','/') })
$stage = "$Destination.$([Guid]::NewGuid()).tmp"
$hashes = @{}
$zip = [IO.Compression.ZipFile]::Open($stage,[IO.Compression.ZipArchiveMode]::Create)
try {
    foreach ($relative in ($files | Sort-Object)) {
        $source = Join-Path $root $relative
        $entry = "$project/$relative"
        $hashes[$entry] = (Get-FileHash -Algorithm SHA256 -LiteralPath $source).Hash
        $item = $zip.CreateEntry($entry,[IO.Compression.CompressionLevel]::Optimal)
        $item.LastWriteTime = [DateTimeOffset]::new(2026,12,13,0,0,0,[TimeSpan]::Zero)
        $stream = $item.Open()
        try { $stream.Write([IO.File]::ReadAllBytes($source)) } finally { $stream.Dispose() }
    }
} finally { $zip.Dispose() }
$read = [IO.Compression.ZipFile]::OpenRead($stage)
try {
    if ($read.Entries.Count -ne $hashes.Count) { throw 'Unexpected archive size.' }
    foreach ($item in $read.Entries) {
        $stream = $item.Open()
        try { $actual = (Get-FileHash -InputStream $stream -Algorithm SHA256).Hash }
        finally { $stream.Dispose() }
        if ($hashes[$item.FullName] -ne $actual) { throw "Invalid file $($item.FullName)" }
    }
} finally { $read.Dispose() }
[IO.File]::Move($stage,$Destination,$true)
Write-Host "Verified $($hashes.Count) files."
Get-FileHash -Algorithm SHA256 -LiteralPath $Destination | Format-List
