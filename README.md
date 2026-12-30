![shake](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/shake.png)

# shake

CLI argument parser for [Bend 2](https://github.com/bendlang/bend). Define flags, options, positionals, environment fallbacks, and subcommands as Bend data, then parse argv and generate help text.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import shake@0.10.0.0/main.bend as Shake
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/shake@0.10.0.0>.
<!-- x-release-please-end -->

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/shake
```

## Usage

<!-- x-release-please-start-version -->
```bend
import shake@0.10.0.0/main.bend as Shake

def spec() -> Shake.Cli:
  Shake.app("hi", "Say hello.", None{},
    [Shake.opt("name", Some{"n"}, Some{"name"}, "Who to greet", False{},
      Some{"world"}, [])],
    [])

def greet(got: Result<&2, &2, Shake.ParseErr, Shake.Matched>) -> String:
  match got:
    case Done{mm}:
      "hello " ++ Maybe.default(&2, String, Shake.get(mm, "name"), "")
    case Fail{ee}:
      Shake.err_text(spec(), ee)

def main() -> IO(Unit):
  do IO<Unit>:
    av : List<&2, String> <- Shake.argv()
    IO.print(greet(Shake.parse(spec(), av)))
```
<!-- x-release-please-end -->

Run `bend hi.bend -- --name Ada` to print `hello Ada`.
