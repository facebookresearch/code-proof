import SafeCompCert.CsemDirect.FastLZ.CompEntry

namespace SafeCompCert.CsemDirect.FastLZ

open CompCert WP

set_option maxRecDepth 100000

def compHead : Statement → Statement
  | .Ssequence s _ => s
  | s => s

def compDrop : Nat → Statement → Statement
  | 0, s => s
  | i + 1, s => compDrop i (compSeqTail s)

def compIfThen : Statement → Statement
  | .Sifthenelse _ a _ => a
  | s => s

def compIfElse : Statement → Statement
  | .Sifthenelse _ _ b => b
  | s => s

def compMainWhile : Statement := compHead (compDrop 12 comp1Main)

def compMainBody : Statement :=
  match compMainWhile with | .Swhile _ b => b | _ => .Sskip

def compMainTail : Statement := compDrop 13 comp1Main

def compHashStmt : Statement := compHead (compDrop 2 compMainBody)

def compExtIf : Statement := compHead (compDrop 10 compMainBody)

def compPatchStmt : Statement := compHead (compDrop 11 compMainBody)

def compBoundarySeq : Statement := compDrop 17 compMainBody

def compLitSeq : Statement := compDrop 26 compMainBody

def compLitDo : Statement :=
  match compLitSeq with | .Ssequence (.Slabel _ s) _ => s | _ => .Sskip

def compLitRest : Statement := compSeqTail compLitSeq

def compLeftoverWhile : Statement := compHead (compDrop 1 compMainTail)

def compLenSeq (rest : Statement) : Statement :=
  .Ssequence (compHead (compDrop 12 compMainBody))
    (.Ssequence (compHead (compDrop 13 compMainBody))
      (.Ssequence (compHead (compDrop 14 compMainBody)) rest))

def compPrologueSeq (rest : Statement) : Statement :=
  .Ssequence (compHead (compDrop 0 comp1Main))
    (.Ssequence (compHead (compDrop 1 comp1Main))
    (.Ssequence (compHead (compDrop 2 comp1Main))
    (.Ssequence (compHead (compDrop 3 comp1Main))
    (.Ssequence (compHead (compDrop 4 comp1Main))
    (.Ssequence (compHead (compDrop 5 comp1Main))
    (.Ssequence (compHead (compDrop 6 comp1Main))
    (.Ssequence (compHead (compDrop 7 comp1Main))
    (.Ssequence (compHead (compDrop 8 comp1Main))
    (.Ssequence (compHead (compDrop 9 comp1Main))
    (.Ssequence (compHead (compDrop 10 comp1Main))
    (.Ssequence (compHead (compDrop 11 comp1Main)) rest)))))))))))

macro "comp_stmt" : tactic => `(tactic| conv => arg 5; arg 2; whnf)

end SafeCompCert.CsemDirect.FastLZ
