"""Expose the specific coefficient constructed in the canonical H1 source."""
from pathlib import Path
import hashlib,sys
source = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(source).hexdigest() == 'd9eb4e771478516b164127a40da09aea1e593a9abcb09ce32db455f4a11fd3d4'
s = source.decode().split('private theorem block_law')[0]
s = s.replace('import OMAReductions.R_oeis_a087597_R1','import CanonicalDescent')
s = s.replace('private theorem reading_quadratic','private theorem precise_reading')
s = s.replace('∃ A B C : ℕ, ∀ k : ℕ,','''∃ A B C : ℕ, A = 10^lo.length*(q-1)*10^(mid.length+1)*
      (readEdges g b (b::v)+(q-1)*readEdges g top (b::hi)) ∧ ∀ k : ℕ,''')
s = s.replace('L+p*(M+r*H), ?_⟩','L+p*(M+r*H), rfl, ?_⟩')
assert 'private theorem precise_reading' in s and 'rfl, ?_⟩' in s
Path(sys.argv[2]).write_text(s+Path(__file__).with_name('leading_wrapper.txt').read_text())
