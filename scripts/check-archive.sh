#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c SOURCE_SHA256SUMS
python3 audit/verify_final_logs.py order.txt audit/R09_full_clean.log
