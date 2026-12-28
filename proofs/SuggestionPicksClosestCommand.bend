# proofs of laws/SuggestionPicksClosestCommand.bend
import Base
import ../src/cli.bend as S
import ../src/eq.bend as Eq
import ../src/walk.bend as Walk
import ../laws/SuggestionPicksClosestCommand.bend as Laws
import ../laws/defs/HelpPages.bend as D1
import ./lemmas/PageReached.bend as PR

# a page's subcommands are read the same way
def hs.same(how: S.How) -> {S.how.subs(how) == Laws.how_subs(how) : List<&2, S.Sub>}:
  match how:
    case S.How{_b, _a, _v, _g, _s, _u}:
      {==}

# the subcommands of the command at a path are those of its help page
def sc.reach(
  +spec: S.Cli,
  +at: List<&2, String>
) -> {S.how.subs(S.page.at(spec, at)) == Laws.subs_at(spec, at) : List<&2, S.Sub>}:
  %PR.page_at(spec, at) : {S.how.subs(S.page.at(spec, at)) == Laws.how_subs(_) : List<&2, S.Sub>}
  hs.same(S.page.at(spec, at))

# the suggestion is made among those subcommands
def sc.among(
  +spec: S.Cli,
  +at: List<&2, String>,
  +word: String
) -> {S.sug.cmd.among(Laws.subs_at(spec, at), word) == S.suggestion(spec, S.Unexpected{at, word}) : Maybe<&2, String>}:
  %sc.reach(spec, at) : {S.sug.cmd.among(_, word) == S.suggestion(spec, S.Unexpected{at, word}) : Maybe<&2, String>}
  {==}

# the candidates are the names and `help`
def nm.same(subs: List<&2, S.Sub>) -> {S.sug.cmds(subs) == Laws.names(subs) : List<&2, String>}:
  match subs:
    case Nil{}:
      {==}
    case Con{hh, tt}:
      match hh:
        case S.Sub{+name, _a, _g, _s}:
          Equal.cong(List<&2, String>, List<&2, String>, ys => name <> ys, S.sug.cmds(tt), Laws.names(tt), nm.same(tt))

def Laws.sug_command(spec, at, word, hh, tt, h_subs, h_new):
  %sc.among(spec, at, word) : {_ == S.sug.best(Laws.names(hh <> tt), word) : Maybe<&2, String>}
  e1 = Equal.sym(List<&2, S.Sub>, Laws.subs_at(spec, at), hh <> tt, h_subs)
  %e1 : {S.sug.cmd.among(_, word) == S.sug.best(Laws.names(hh <> tt), word) : Maybe<&2, String>}
  e2 = Equal.sym(Bool, Laws.answers(hh <> tt, word), False{}, h_new)
  %e2 : {S.sug.cmd.new(_, S.sug.cmds(hh <> tt), word) == S.sug.best(Laws.names(hh <> tt), word) : Maybe<&2, String>}
  %nm.same(hh <> tt) : {S.sug.best(S.sug.cmds(hh <> tt), word) == S.sug.best(_, word) : Maybe<&2, String>}
  {==}

def Laws.sug_no_commands(spec, at, word, h_subs):
  %sc.among(spec, at, word) : {_ == None{} : Maybe<&2, String>}
  e1 = Equal.sym(List<&2, S.Sub>, Laws.subs_at(spec, at), [], h_subs)
  %e1 : {S.sug.cmd.among(_, word) == None{} : Maybe<&2, String>}
  {==}

# among any subcommands, one of their names gets no suggestion
def nm.known(
  subs: List<&2, S.Sub>,
  +word: String,
  h_old: {Laws.answers(subs, word) == True{} : Bool}
) -> {S.sug.cmd.among(subs, word) == None{} : Maybe<&2, String>}:
  match subs:
    case Nil{}:
      {==}
    case Con{+hh, +tt}:
      e1 = Equal.sym(Bool, Laws.answers(hh <> tt, word), True{}, h_old)
      %e1 : {S.sug.cmd.new(_, S.sug.cmds(hh <> tt), word) == None{} : Maybe<&2, String>}
      {==}

def Laws.sug_command_named(spec, at, word, h_old):
  %sc.among(spec, at, word) : {_ == None{} : Maybe<&2, String>}
  nm.known(Laws.subs_at(spec, at), word, h_old)

# the type of a proof that these subcommands answer to what a Maybe holds
def an.all(mm: Maybe<&2, String>, +subs: List<&2, S.Sub>) -> Type:
  match mm:
    case None{}:
      Unit
    case Some{ss}:
      {Laws.answers(subs, ss) == True{} : Bool}

# an `or` holds by its second side
def or.right(aa: Bool, bb: Bool, h_b: {bb == True{} : Bool}) -> {Bool.or(aa, bb) == True{} : Bool}:
  match aa:
    case True{}:
      {==}
    case False{}:
      h_b

# a subcommand put in front answers to its own name, and to what those after
# it answer
def an.head(
  hit: Bool,
  +hh: S.Sub,
  rest: Maybe<&2, S.Sub>,
  is_help: Bool,
  h_or: {Bool.or(is_help, Bool.or(hit, Maybe.is_some(&2, S.Sub, rest))) == True{} : Bool}
) -> {Bool.or(is_help, Maybe.is_some(&2, S.Sub, Bool.pick(Maybe<&2, S.Sub>, hit, Some{hh}, rest))) == True{} : Bool}:
  match hit:
    case True{}:
      or.right(is_help, True{}, {==})
    case False{}:
      h_or

# an `or` holds with one more way in the middle
def an.or(
  aa: Bool,
  mid: Bool,
  cc: Bool,
  h_or: {Bool.or(aa, cc) == True{} : Bool}
) -> {Bool.or(aa, Bool.or(mid, cc)) == True{} : Bool}:
  match aa:
    case True{}:
      {==}
    case False{}:
      or.right(mid, cc, h_or)

# what the later subcommands answer, all of them do
def an.tail(
  hh: S.Sub,
  +tt: List<&2, S.Sub>,
  mm: Maybe<&2, String>,
  h_mm: an.all(mm, tt)
) -> an.all(mm, hh <> tt):
  match hh:
    case S.Sub{+name, +ab, +ar, +su}:
      match mm:
        case None{}:
          Unit{}
        case Some{+ss}:
          an.head(String.eq(name, ss), S.Sub{name, ab, ar, su}, S.find_sub(tt, ss), String.eq(ss, "help"),
            an.or(String.eq(ss, "help"), String.eq(name, ss), Maybe.is_some(&2, S.Sub, S.find_sub(tt, ss)), h_mm))

# the first subcommand answers to its own name
def an.own(
  +name: String,
  hh: S.Sub,
  +tt: List<&2, S.Sub>,
  h_name: {S.help.sub_name(hh) == name : String}
) -> {Laws.answers(hh <> tt, name) == True{} : Bool}:
  match hh:
    case S.Sub{+nn, +ab, +ar, +su}:
      %h_name : {Laws.answers(S.Sub{nn, ab, ar, su} <> tt, _) == True{} : Bool}
      e1 = Equal.sym(Bool, String.eq(nn, nn), True{}, Eq.string_eq_self(nn))
      %e1 : {Bool.or(String.eq(nn, "help"), Maybe.is_some(&2, S.Sub,
          Bool.pick(Maybe<&2, S.Sub>, _, Some{S.Sub{nn, ab, ar, su}}, S.find_sub(tt, nn)))) == True{} : Bool}
      or.right(String.eq(nn, "help"), True{}, {==})

# a pick of two answered words is answered
def an.pick(
  near: Bool,
  +cc: String,
  +ww: String,
  +subs: List<&2, S.Sub>,
  h_cc: {Laws.answers(subs, cc) == True{} : Bool},
  h_ww: {Laws.answers(subs, ww) == True{} : Bool}
) -> an.all(Bool.pick(Maybe<&2, String>, near, Some{cc}, Some{ww}), subs):
  match near:
    case True{}:
      h_cc
    case False{}:
      h_ww

# keeping an answered word against an answered one leaves an answered one
def an.keep(
  close: Bool,
  +typed: String,
  +cc: String,
  rest: Maybe<&2, String>,
  +subs: List<&2, S.Sub>,
  h_cc: {Laws.answers(subs, cc) == True{} : Bool},
  h_rest: an.all(rest, subs)
) -> an.all(S.sug.keep(close, typed, cc, rest), subs):
  match close:
    case False{}:
      h_rest
    case True{}:
      match rest:
        case None{}:
          h_cc
        case Some{+ww}:
          an.pick(Nat.is_le(S.osa(typed, cc), S.osa(typed, ww)), cc, ww, subs, h_cc, h_rest)

# the closest of the candidates is answered
def an.best(subs: List<&2, S.Sub>, +typed: String) -> an.all(S.sug.best(S.sug.cmds(subs), typed), subs):
  match subs:
    case Nil{}:
      an.keep(S.sug.close(typed, "help"), typed, "help", None{}, [], {==}, Unit{})
    case Con{+hh, +tt}:
      an.keep(S.sug.close(typed, S.help.sub_name(hh)), typed, S.help.sub_name(hh), S.sug.best(S.sug.cmds(tt), typed),
        hh <> tt, an.own(S.help.sub_name(hh), hh, tt, {==}),
        an.tail(hh, tt, S.sug.best(S.sug.cmds(tt), typed), an.best(tt, typed)))

# a word suggested when the typed one is new is answered
def an.new(
  known: Bool,
  +subs: List<&2, S.Sub>,
  +word: String
) -> an.all(S.sug.cmd.new(known, S.sug.cmds(subs), word), subs):
  match known:
    case True{}:
      Unit{}
    case False{}:
      an.best(subs, word)

# a word suggested among these subcommands is answered by them
def an.among(subs: List<&2, S.Sub>, +word: String) -> an.all(S.sug.cmd.among(subs, word), subs):
  match subs:
    case Nil{}:
      Unit{}
    case Con{+hh, +tt}:
      an.new(S.cmd.known(hh <> tt, word), hh <> tt, word)

def Laws.sug_command_answers(spec, at, word, ss, h_sug):
  %h_sug : an.all(_, Laws.subs_at(spec, at))
  %sc.among(spec, at, word) : an.all(_, Laws.subs_at(spec, at))
  an.among(Laws.subs_at(spec, at), word)
