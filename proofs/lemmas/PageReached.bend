# the page an error's path leads to is the one `help` reaches
import Base
import ../../src/cli.bend as S
import ../../laws/defs/HelpPages.bend as D1

# down a path from any page
def page_go(path: List<&2, String>, how: S.How) -> {S.page.go(path, how) == D1.reach(path, how) : S.How}:
  match path:
    case Nil{}:
      {==}
    case Con{+hh, tt}:
      page_go(tt, S.help.step(how, hh))

# down a path from the root
def page_at(
  spec: S.Cli,
  path: List<&2, String>
) -> {S.page.at(spec, path) == D1.reach(path, D1.root(spec)) : S.How}:
  match spec:
    case S.Cli{+n, a, v, args, subs}:
      page_go(path, S.How{n, a, v, args, subs, n})
