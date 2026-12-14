.PHONY: build audit check

build:
	lake exe cache get
	lake build

audit:
	lake env lean AxiomAudit.lean

check: build audit
