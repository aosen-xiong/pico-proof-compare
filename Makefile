.PHONY: compare antt rocq lean agda isabelle dafny
compare:
	python3 antt/compare-vpa.py rocq/ViewpointAdaptation.v
antt:
	bash antt/check.sh
rocq:
	$(MAKE) -C rocq
lean:
	lean lean/Qualifiers.lean
agda:
	cd agda && agda Qualifiers.agda
isabelle:
	isabelle build -D isabelle
dafny:
	dafny verify dafny/Qualifiers.dfy
