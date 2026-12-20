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
isabelle:
	isabelle build -D isabelle
dafny:
	dafny verify dafny/*.dfy

# Locally installed arm64 tools are optional. Keep the dual-kernel Linux
# target separate from native macOS checking.
.PHONY: antt-native
antt-native:
	cd antt && $(ANTT) check --no-cache src

ANTT ?= $(if $(wildcard .tools/bin/antt),$(abspath .tools/bin/antt),antt)
AGDA ?= $(if $(wildcard .tools/bin/agda),$(abspath .tools/bin/agda),agda)
