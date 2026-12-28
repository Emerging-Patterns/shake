# For an `Unexpected{at, word}`, let `cmd` be the command at `at`, reached as
# `help(spec, at)` reaches it (laws/HelpFollowsPath.bend). When `cmd` has
# subcommands and `word` is none of the words that select one or ask for help
# there, the **candidates** are the names of its subcommands, in spec order,
# then `help`; otherwise there are none. `suggestion(spec, err)` is the
# closest close candidate to `word`, as laws/SuggestionPicksClosestLong.bend
# measures it, and `None` when none is close. So a word it suggests is always
# one that command answers. A word that already is such a word was refused for
# where it stands, as after `--`, and not for its spelling.
import Base
import ../main.bend as Shake
import ../src/cli.bend as S
import ./defs/HelpPages.bend as D1

# the subcommands of a page's command
def how_subs(how: S.How) -> List<&2, S.Sub>:
  S.How{_b, _a, _v, _g, subs, _u} = how
  subs

# the subcommands of the command at a path, reached as `help` reaches it
def subs_at(spec: Shake.Cli, at: List<&2, String>) -> List<&2, S.Sub>:
  how_subs(D1.reach(at, D1.root(spec)))

# whether a word selects one of these subcommands, or is `help`
def answers(+subs: List<&2, S.Sub>, +word: String) -> Bool:
  Bool.or(String.eq(word, "help"), Maybe.is_some(&2, S.Sub, S.find_sub(subs, word)))

# the names of these subcommands, in order, then `help`
def names(subs: List<&2, S.Sub>) -> List<&2, String>:
  match subs:
    case Nil{}:
      ["help"]
    case Con{hh, tt}:
      S.Sub{name, _a, _g, _s} = hh
      name <> names(tt)

# LAW: a word no subcommand answers to is measured against the names of the
# subcommands where it stands, and `help`
law sug_command:
  for +spec: Shake.Cli
  for +at: List<&2, String>
  for +word: String
  for +hh: S.Sub
  for +tt: List<&2, S.Sub>
  for h_subs: {subs_at(spec, at) == hh <> tt : List<&2, S.Sub>}
  for h_new: {answers(hh <> tt, word) == False{} : Bool}
  {Shake.suggestion(spec, S.Unexpected{at, word}) == S.sug.best(names(hh <> tt), word) : Maybe<&2, String>}

# LAW: where a command has no subcommands, nothing is suggested
law sug_no_commands:
  for +spec: Shake.Cli
  for +at: List<&2, String>
  for +word: String
  for h_subs: {subs_at(spec, at) == [] : List<&2, S.Sub>}
  {Shake.suggestion(spec, S.Unexpected{at, word}) == None{} : Maybe<&2, String>}

# LAW: a word that is spelled as one of them gets no suggestion
law sug_command_named:
  for +spec: Shake.Cli
  for +at: List<&2, String>
  for +word: String
  for h_old: {answers(subs_at(spec, at), word) == True{} : Bool}
  {Shake.suggestion(spec, S.Unexpected{at, word}) == None{} : Maybe<&2, String>}

# LAW: a suggested word is one the command answers there
law sug_command_answers:
  for +spec: Shake.Cli
  for +at: List<&2, String>
  for +word: String
  for +ss: String
  for h_sug: {Shake.suggestion(spec, S.Unexpected{at, word}) == Some{ss} : Maybe<&2, String>}
  {answers(subs_at(spec, at), ss) == True{} : Bool}
