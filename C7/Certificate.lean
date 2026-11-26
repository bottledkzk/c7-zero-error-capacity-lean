module
public import C7.Circuit
public meta import C7.Circuit

@[expose] public section

namespace C7.Certificate
open C7.Circuit

def natural (s : String) := s.toNat?.getD 0

def fields (s : String) :=
  if s.isEmpty then [] else s.splitOn " "

def edge (s : String) : Edge :=
  match s.splitOn "," with
  | [a,b] => (natural a, natural b)
  | _ => (0,0)

def parse (s : String) : Row :=
  match s.splitOn "|" with
  | [d,n,es,ps] => row (natural d) (natural n) ((fields es).map edge) ((fields ps).map natural)
  | _ => row 0 0 [] []

def rows : Array Row :=
  (((include_str "../certificate/circuit.txt").splitOn "\n").filter (!·.isEmpty) |>.map parse).toArray

def table (i : Nat) : Row := rows[i]?.getD (row 0 0 [] [])

/-- Cardinality of the 680-use code constructed here. -/
def M : Nat :=
  7633948823867550892407620801708817364527153465332931133832200683169686574628222870190511261047553115494770461238078131557701703703800262195789495025723389095786835171215112714970503527620230384820083120099200089228978707327930585711305002430593708990652675379414482186985871560759445743966943196460295305033868281347932091009502346201926884300706689

/-- Cardinality in Leo Tang's 30 October 2026 certificate at the same length. -/
def tangM : Nat :=
  7633940195574717386482425421850574306036329897638524121746581669445079452324598240940215297050166115096998082011440047894668645049922029677807453678039575894778454413370257013143357628408029229204112500314458621233356035294628792624950210791976720658426797885223161608136397612229189181890813312788998016648155959602112054282616545822402349115086721

private theorem accepted :
    check table 11217 = true ∧ (table 11216).width = 680 ∧ (table 11216).count = M := by
  native_decide

/-- An actual list of distinct, pairwise distinguishable words over Fin 7. -/
theorem block_code : ∃ A : Language, Code A 680 M := by
  obtain ⟨pass, width, count⟩ := accepted
  exact ⟨family table 11216, width ▸ count ▸ (check_sound pass 11216 (by decide)).1⟩

theorem repeated_codes (k : Nat) : ∃ A : Language, Code A (680*k) (M^k) :=
  block_code.elim fun _ h => h.powers k

theorem improves_tang : tangM < M := by decide

set_option exponentiation.threshold 12000 in
theorem rate_interval :
    3258838710861247^680 < M * 10^10200 ∧ M * 10^10200 < 3258838710861248^680 := by
  decide

end C7.Certificate
