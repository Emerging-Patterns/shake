# shake reference

## Public interface

`main.bend` is the whole public interface (everything under `src/` is internal and may change in any release):

- **Types:** `Shake.Cli`, `Shake.Sub`, `Shake.Arg`, `Shake.Matched`, `Shake.ParseErr`, `Shake.SpecErr`, `Shake.Var`, `Shake.Read`, `Shake.ReadErr`
- **Builders:** `app`, `sub`, `flag`, `opt`, `many`, `pos`, `rest`, `env`, `read_flag`, `read_value`
- **Validation:** `check`, `spec_err_text`, `check_reads`, `read_err_text`
- **Parsing:** `parse`, `parse_env`
- **Readers:** `get`, `get_all`, `on`, `sub_name`, `sub_of`, `at`, `path_of`
- **Help & errors:** `help`, `err_text`, `help_path`, `version_of`, `err_path`, `suggestion`
- **IO:** `argv`, `env_vars`

On Bend 2.0.32+, `IO.args()` starts with the program as invoked (`hi.bin` or `hi.bend`), so pass `Shake.argv()` rather than raw `IO.args()`.

## Validating specs and reads

`check(spec)` lists contradictions in a spec (e.g., a rest positional that is not last, duplicate names or spellings, a subcommand named `help`, a default outside choices, or a required positional after an optional one). `parse` does not call it automatically; check your spec at startup or in your laws.

To catch misspelled option names when reading `Matched`, declare your reads and check them against the spec:

```bend
def reads() -> List<&2, Shake.Read>:
  [Shake.read_flag([], "verbose"),
   Shake.read_value(["greet"], "name"), Shake.read_value(["greet"], "tag")]
```

`check_reads(spec(), reads())` returns `[]` when every read is valid, or reports unknown command paths, unknown argument names, and flag/value mismatches (`read_err_text` formats a single-line report).

## Help, version, suggestions, and subcommands

- `parse` reports help requests on `tool help`, `tool help <cmd>`, `tool --help`, `tool -h`, or `tool <cmd> --help` unless the command declares its own `help`/`h` option. Use `help_path` and `help` to render usage.
- A spec with a version reports `NeedVersion{}` on `--version` / `-V` at the root (unless overridden); `version_of` formats `name version`.
- Mistyped long options and subcommands include clap-style suggestions in `err_text` (also available via `suggestion`).
- Read matches one command level at a time using `get`, `get_all`, `on`, `sub_name`, `sub_of`, and `at`. A rest positional stores remaining words under one name (`get_all`).

## Environment variables

`env(arg, "NAME")` adds an environment fallback (like clap's `.env("NAME")`). Use `parse_env(spec, words, vars)` with `env_vars(spec)` so arguments resolve in order: CLI words → env var → default:

```bend
def main() -> IO(Unit):
  do IO<Unit>:
    av : List<&2, String> <- Shake.argv()
    ev : List<&2, Shake.Var> <- Shake.env_vars(spec())
    IO.print(greet(Shake.parse_env(spec(), av, ev)))
```

An empty env var counts as unset. A flag env var enables the flag unless its value (case-insensitive) is `0`, `false`, `no`, `off`, `n`, or `f`. Env values outside `choices` fail with `BadValue`. Help text appends `[env: NAME]`. `parse` ignores env vars.

## Bend runtime options (`+RTS`)

On Bend 2.0.38+, the compiled runtime reads only its own bracketed flags before `shake` runs:

- Runtime flags go between `+RTS` and `-RTS` (e.g. `tool +RTS --threads 4 -RTS add 1 2`, or via `BENDRTS`).
- `--RTS` stops runtime option parsing and passes all remaining arguments untouched.
- `--` ends `shake`'s option parsing so subsequent tokens are treated as positionals (e.g. `tool add -- -5 3`).

## Demo & repository layout

```bash
git clone https://github.com/Emerging-Patterns/shake
cd shake
mkdir -p bin
bend examples/demo/main.bend -o bin/demo.bin
bin/demo.bin help
bin/demo.bin greet --name Ada -v
```

- `main.bend` — public interface
- `src/` — internal implementation
- `laws/` & `proofs/` — quantified guarantees (`LAWS.bend`, `PROOF.bend`, checked by `nix flake check`)
- `examples/demo/` — runnable example
- `docs/rfc/` — design specifications
