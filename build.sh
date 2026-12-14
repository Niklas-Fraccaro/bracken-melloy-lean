#!/bin/sh
set -eu

cd "$(dirname "$0")"
exec lake build BrackenMelloy +BrackenMelloy.Audit
