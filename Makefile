.PHONY: compare antt rocq lean agda isabelle dafny
compare:
	python3 antt/compare-vpa.py rocq/ViewpointAdaptation.v
antt:
	bash antt/check.sh
rocq:
	$(MAKE) -C rocq
lean:
	cd lean && lake build
agda:
	cd agda && XDG_DATA_HOME="$(abspath .tools/data)" $(AGDA) --safe Pico.agda
ifneq (,$(wildcard .tools/Isabelle2026/bin/isabelle))
ISA_ENV := env USER_HOME="$(abspath .tools/isa-pico)" PATH="$(abspath .tools/Isabelle2026/bin):$(PATH)"
endif
isabelle:
	$(ISA_ENV) isabelle build -D isabelle
.PHONY: isabelle-audit
isabelle-audit:
	$(ISA_ENV) python3 benchmarks/check-isabelle.py
dafny:
	dafny verify dafny/*.dfy

# Locally installed arm64 tools are optional. Keep the dual-kernel Linux
# target separate from native macOS checking.
.PHONY: antt-native
antt-native:
	cd antt && $(ANTT) check --no-cache src

ANTT ?= $(if $(wildcard .tools/bin/antt),$(abspath .tools/bin/antt),antt)
AGDA ?= $(if $(wildcard .tools/bin/agda),$(abspath .tools/bin/agda),agda)

FSTAR ?= $(if $(wildcard .tools/fstar/bin/fstar.exe),$(abspath .tools/fstar/bin/fstar.exe),fstar.exe)
.PHONY: fstar fstar-audit
fstar:
	FSTAR="$(FSTAR)" python3 benchmarks/check-fstar.py
fstar-audit:
	FSTAR="$(FSTAR)" python3 benchmarks/check-fstar.py --measure

.PHONY: agda-audit
agda-audit:
	XDG_DATA_HOME="$(abspath .tools/data)" AGDA="$(AGDA)" python3 benchmarks/audit-agda.py
