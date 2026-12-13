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

ARCH=x64

lib/cake.S:
	@mkdir -p $(@D)
	@if [ ! -f "../../bootstrap/compilation/x64/$(@F)" ] ; then $(MAKE) download ; else cp ../../bootstrap/compilation/x64/$(@F) $@ ; fi

download:
	@echo "$(red)Could not find \`cake.S\`. Downloading the latest version from CakeML's GitHub releases.$(reset)"
	curl -LO https://github.com/CakeML/cakeml/releases/latest/download/cake-$(ARCH).tar.gz
	@tar -zxf cake-$(ARCH).tar.gz -C lib --strip-components 1 cake-$(ARCH)/cake.S
	@rm cake-$(ARCH).tar.gz

lib/cake: lib/cake.S ../../../basis/basis_ffi.c
	@mkdir -p $(@D)
	$(CC) $(CFLAGS) $^ $(LOADLIBES) $(EVALFLAG) -o $@ $(LDFLAGS) $(LDLIBS)

clean:
	rm -rf lib *.cake.S *.cake
