#!/usr/bin/env bash
# Run in an unpacked project with Elan and the pinned dependencies available.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SOURCES.sha256
else
  shasum -a 256 -c SOURCES.sha256
fi
lean --version
lake --no-cache --wfail build
lake env lean -DwarningAsError=true CheckCertificate.lean
echo "Certificate checks passed."
