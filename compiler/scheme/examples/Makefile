.PHONY: all clean

OS ?= $(shell uname)

ifeq ($(OS),Windows_NT)
	PREF =
	SUFF = .exe
	EVALFLAG =
else
	PREF = ./
	SUFF =
	EVALFLAG = -DEVAL
endif

CAKEOPT = --sexp=true --call=false --skip_type_inference=true --exclude-prelude=true

ifeq ($(OS),Darwin)
	EVALFLAG =
endif

ALL = $(patsubst %.scm,%.cake$(SUFF),$(wildcard *.scm))

CFLAGS+=-O2
CFLAGS+=-Wall -Wextra -Werror -Wno-unused-parameter
LDLIBS+=-lm

all: $(ALL)

%.cake.S: %.scm cake scheme_compiler$(SUFF)
	cat $< | $(PREF)scheme_compiler$(SUFF) | $(PREF)cake$(SUFF) $(CAKEOPT) > $@

%.cake$(SUFF) : %.cake.S ../../../basis/basis_ffi.c
	$(CC) $(CFLAGS) $< ../../../basis/basis_ffi.c basis_scheme.c $(LOADLIBES) $(LDLIBS) -o $@ $(LDFLAGS)

scheme_compiler.S: ../compilation/scheme_compiler.S
	cp $< $@

scheme_compiler$(SUFF): scheme_compiler.S ../../../basis/basis_ffi.c
	$(CC) $(CFLAGS) -o $@ scheme_compiler.S ../../../basis/basis_ffi.c $(LDLIBS)

cake.S: ../../bootstrap/compilation/x64/cake.S
	cp $< $@

../../bootstrap/compilation/x64/cake.S:
	@echo "Missing $@: build it by running Holmake in compiler/bootstrap/compilation/x64"
	@exit 1

cake$(SUFF): cake.S ../../../basis/basis_ffi.c
	$(CC) $(CFLAGS) $< ../../../basis/basis_ffi.c $(LOADLIBES) $(EVALFLAG) -o $@ $(LDFLAGS) $(LDLIBS)

clean:
	rm cake$(SUFF) cake.S scheme_compiler$(SUFF) scheme_compiler.S *.cake.S *.cake$(SUFF)
