"""Assemble a single clean official submission with the canonical parent as its only import."""
from pathlib import Path
import hashlib

def main():
    root=Path(__file__).resolve().parent
    target=root/'submission/proofs/oeis-a239207.R1.H1.lean'
    names=['PartitionCountsRepacked','PrimeCertificateCore','PrimeCertificateQuadratic','PrimeCertificateCounting',
           'PrimeCertificateQuadraticSound','PrimeCertificateScalarSound',
           'PackedRows','ProofDataCore','ChunkKernel','ProofDataFinal','CheckedWitnesses']
    header="""import OMAReductions.R_oeis_a239207_R1

-- Problem: OEIS A239207, finite prime witnesses for 2 ≤ n ≤ 1000.
-- Credit: @tharunekam
-- The original conjecture is due to Zhi-Wei Sun. @goldjoshua81-dev contributed the accepted
-- reduction and a prior numerical search. Every prime used below has a checked order certificate.
-- The verified partition-count recurrences are adapted, with attribution below, from OEIS A000009.
"""
    pieces=[header]
    for name in names:
        lines=(root/(name+'.lean')).read_text().splitlines()
        pieces.append('\n'.join(l for l in lines if not l.startswith('import ')).strip())
    content=('\n\n'.join(pieces)+'\n').encode()
    assert len(content)<=512*1024,len(content)
    target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(content)
    print(len(content),hashlib.sha256(content).hexdigest())

if __name__=='__main__':main()
