#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lake exe cache get
python3 -B build-support/complete/rows.py
lake build Erdos197Density.Rows.CompleteBatch.Certificates
python3 -B build-support/certificates.py
lake build Erdos197Density.RequiredNumericBounds
lake build Erdos197Density Erdos197Density.FinalAudit
lake env lean Erdos197Density/FinalAudit.lean
