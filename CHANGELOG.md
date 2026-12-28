# Changelog

## [0.10.0](https://github.com/Emerging-Patterns/shake/compare/v0.9.0...v0.10.0) (2026-12-28)


### Features

* a mistyped subcommand is told the one it is close to ([#87](https://github.com/Emerging-Patterns/shake/issues/87)) ([2589a1f](https://github.com/Emerging-Patterns/shake/commit/2589a1ff9cc5e6335d7713a625d8c221bdda80f1))

## [0.9.0](https://github.com/Emerging-Patterns/shake/compare/v0.8.0...v0.9.0) (2026-11-16)


### Bug Fixes

* **lint:** clear bolt 1.65 findings (ez 1.16.0, bolt 1.65.0) ([755726a](https://github.com/Emerging-Patterns/shake/commit/755726aaf8164bcd0472af13e01bee58d7c31592))

## [0.8.0](https://github.com/Emerging-Patterns/shake/compare/v0.7.0...v0.8.0) (2026-10-25)


### Features

* **nix:** build and check on x86_64-linux, aarch64-linux and aarch64-darwin ([#69](https://github.com/Emerging-Patterns/shake/issues/69)) ([3222a84](https://github.com/Emerging-Patterns/shake/commit/3222a8415f1a4cd717e94301c2da9141f9cf7e4f))

## [0.7.0](https://github.com/Emerging-Patterns/shake/compare/v0.6.0...v0.7.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* ParseErr has a new constructor, NeedVersion{}; a program that matches on ParseErr exhaustively needs a case for it.

### Features

* clap's -h and --version, an Arguments block, argument names in errors, checked reads ([#66](https://github.com/Emerging-Patterns/shake/issues/66)) ([2b8a804](https://github.com/Emerging-Patterns/shake/commit/2b8a80486548fde544b941fdfa1acbc2601332a5))

## [0.6.0](https://github.com/Emerging-Patterns/shake/compare/v0.5.0...v0.6.0) (2026-10-23)


### ⚠ BREAKING CHANGES

* on bend 2.0.38 a compiled shake program receives a plain `--` itself, so `tool add -- -5 3` binds `-5` and `3` (the doubled `-- --` the README asked for now binds a literal `--`), and `--threads`, `--gpu`, `--gpu-build` and `--bend-help` reach the parser as the program's own words; runtime options go inside `+RTS ... -RTS`.

### Bug Fixes

* port to bend 2.0.38 ([#61](https://github.com/Emerging-Patterns/shake/issues/61)) ([381d299](https://github.com/Emerging-Patterns/shake/commit/381d29954ead0ac747839cd221c7ee24f8cd3ee8))

## [0.5.0](https://github.com/Emerging-Patterns/shake/compare/v0.4.0...v0.5.0) (2026-10-02)


### Features

* env-var fallbacks and did-you-mean for unknown flags ([#57](https://github.com/Emerging-Patterns/shake/issues/57)) ([24d4c82](https://github.com/Emerging-Patterns/shake/commit/24d4c8298af9c8a4cfdd0f4994c62985a487399e))

## [0.4.0](https://github.com/Emerging-Patterns/shake/compare/v0.3.0...v0.4.0) (2026-09-30)


### Bug Fixes

* a one-line package description on the hub ([#52](https://github.com/Emerging-Patterns/shake/issues/52)) ([5d227b1](https://github.com/Emerging-Patterns/shake/commit/5d227b1aeba555cbebf783b8c8fe803cec914544))

## [0.3.0](https://github.com/Emerging-Patterns/shake/compare/v0.2.0...v0.3.0) (2026-09-29)


### ⚠ BREAKING CHANGES

* shake needs bend 2.0.32 or later: argv() drops the first word of IO.args, which on older bend is a real argument. A bare --help is now a request for help (help_path is Some) instead of an UnknownFlag error.

### Features

* bend 2.0.34, argv drops the program name, --help asks for help ([#49](https://github.com/Emerging-Patterns/shake/issues/49)) ([4957476](https://github.com/Emerging-Patterns/shake/commit/49574769bf80454fecdf4e1d67193da9f62abeba))

## [0.2.0](https://github.com/Emerging-Patterns/shake/compare/v0.1.1...v0.2.0) (2026-09-25)


### ⚠ BREAKING CHANGES

* each command keeps its own bindings, as clap does (RFC REVIEW-16)
* a repeated option is refused; `many` declares one that repeats (RFC REVIEW-4, reversed)
* `get` answers Maybe<String> (RFC REVIEW-11)

### Features

* `get` answers Maybe&lt;String&gt; (RFC REVIEW-11) ([468c307](https://github.com/Emerging-Patterns/shake/commit/468c307aa2e150fae1ddaea717303fa7e3945b35))
* a repeated option is refused; `many` declares one that repeats (RFC REVIEW-4, reversed) ([7dbd341](https://github.com/Emerging-Patterns/shake/commit/7dbd3418ac7a79cfb8ea777a68ef688dd4ef994b))
* check reports a spec that contradicts itself (RFC REVIEW-7) ([dacf3f8](https://github.com/Emerging-Patterns/shake/commit/dacf3f856cb5552336807db4a9b934fcc7e0f144))
* each command keeps its own bindings, as clap does (RFC REVIEW-16) ([1b39897](https://github.com/Emerging-Patterns/shake/commit/1b398974ee9b087d20468404cafe2f0a4606bd35))
* short options cluster (RFC REVIEW-14) ([032b525](https://github.com/Emerging-Patterns/shake/commit/032b525d6c077df3a35dc988e75903dce3483ad1))


### Bug Fixes

* `-n=Ada` binds `Ada` (RFC REVIEW-5, reversed) ([100d479](https://github.com/Emerging-Patterns/shake/commit/100d4799f8a172da28735b1f01f6611f02582c21))
* a letter after a failed one in a short cluster keeps the failure ([3227fd5](https://github.com/Emerging-Patterns/shake/commit/3227fd5a6b3b85a77623b609da5902a6be6a1a20))
* a missing option value is NoValue, not Missing (RFC REVIEW-12) ([9517533](https://github.com/Emerging-Patterns/shake/commit/95175333f36219961e3c6a751b6e8da1f4fab328))
* a repeated option's last value wins for `get` (RFC REVIEW-4) ([c464a6b](https://github.com/Emerging-Patterns/shake/commit/c464a6b106029e3ecfff8e0ed6e2017f25fbe282))
* an option's value is checked against its own command's choices ([aa4f9ed](https://github.com/Emerging-Patterns/shake/commit/aa4f9edee2eda805d325afdf04351dec4ac56b94))
* errors name the command they happened in (RFC REVIEW-13) ([b5a4eb7](https://github.com/Emerging-Patterns/shake/commit/b5a4eb7e9bebbce5bfe8e394fe30f4259cc69307))
* parse refuses an unknown name after `help` (RFC REVIEW-6) ([6d92a42](https://github.com/Emerging-Patterns/shake/commit/6d92a4285f2b844b4b644589fe05414f3077407c))
