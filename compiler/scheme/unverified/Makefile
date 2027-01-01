all: lib/scheme_interpreter lib/unverified_scheme_compiler
.PHONY: all clean

%.cake.S: %.scm lib/cake lib/unverified_scheme_compiler
	cat $< | ./lib/unverified_scheme_compiler | ./lib/cake $(CAKEOPT) > $@

%.cake: %.cake.S ../../../basis/basis_ffi.c
	$(CC) $(CFLAGS) $^ $(LOADLIBES) $(LDLIBS) -o $@ $(LDFLAGS)

lib/scheme_interpreter: Interpreter.hs Scheme.hs
lib/unverified_scheme_compiler: Compiler.hs Scheme.hs
lib/scheme_interpreter lib/unverified_scheme_compiler:
	@mkdir -p $(@D)
	ghc $^ -main-is $(basename $<) -outputdir lib -o $@

CFLAGS+=-O2
CFLAGS+=-Wall -Wextra -Werror -Wno-unused-parameter
LDLIBS+=-lm

lib/cake.S: ../../bootstrap/compilation/x64/cake.S
	@mkdir -p $(@D)
	cp $< $@

../../bootstrap/compilation/x64/cake.S:
	@echo "Missing $@: build it by running Holmake in compiler/bootstrap/compilation/x64"
	@exit 1

lib/cake: lib/cake.S ../../../basis/basis_ffi.c
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $^ $(LOADLIBES) $(EVALFLAG) -o $@ $(LDFLAGS) $(LDLIBS)

clean:
	rm -rf lib *.cake.S *.cake
