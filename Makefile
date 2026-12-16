LAKE ?= lake
LEAN ?= lean
# Some Lean modules take several GB per process.
JOBS ?= 3
export LEAN_NUM_THREADS = $(JOBS)

PACKAGES := theory_primefield theory_ecgroup theory_ntt theory_gf2poly theory_ecpp \
            spec_framework axm_spec spec_audit axm_tls_app
RSA_PSS := security-proofs/rsa-pss

all: build

# The two workspaces share local packages, so build them in sequence.
build:
	$(LAKE) build $(addprefix @,$(PACKAGES))
	cd $(RSA_PSS) && $(LAKE) exe cache get
	cd $(RSA_PSS) && $(LAKE) build @axm_machine @axm_rsapss

tls-app:
	$(LAKE) build tls-app

check: build spec-size
	cd $(RSA_PSS) && $(LAKE) lean ../../tools/security-proofs/CheckRsaPss.lean
	cd $(RSA_PSS) && python3 ../../tools/security-proofs/tcb_size.py . | diff -u tcb_size.csv -

kernel-check: check
	@set -e; for pkg in theory/* spec-framework spec spec/audit tls-app; do \
		modules=$$(cd "$$pkg/.lake/build/lib/lean" && find . -name '*.olean' | \
			cut -d/ -f2 | sed 's/\.olean$$//' | sort -u); \
		$(LAKE) env leanchecker $$modules; \
	done
	cd $(RSA_PSS) && $(LAKE) env leanchecker Machine RsaPss

oid-registry:
	python3 -B tools/oid-registry/generate.py spec/generated/OpenSslOidTable.lean

spec-size:
	$(LEAN) --run spec/audit/ValidateSpecSize.lean

spec-size-update:
	$(LEAN) --run spec/audit/ValidateSpecSize.lean --update

.PHONY: all build tls-app check kernel-check oid-registry spec-size spec-size-update
