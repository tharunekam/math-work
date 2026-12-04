"""Replay the bounded graph enumeration and exact Gram proof for K24/25.

Run without flags for the main enumeration, or with --all for its five-site
and two-triangle prerequisite computations. The run compares all receipts.
"""
import argparse
from collections import Counter
import hashlib,json,sys,subprocess,tempfile
from pathlib import Path

base=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def require(actual,expected):
    if digest(actual)!=digest(expected):raise AssertionError(f'mismatch: {Path(actual).name} / {Path(expected).name}')
def output(args,p):
    with open(p,'wb') as f:subprocess.run(args,check=True,stdout=f)

def main():
    cli=argparse.ArgumentParser();cli.add_argument('--all',action='store_true');args=cli.parse_args()
    with tempfile.TemporaryDirectory() as d:
        d=Path(d)
        if args.all:
            for src,dst in [
                    ('classify_k5_three.py','classify_k5_three.json'),
                    ('hexagon_five_budget_five.py','hexagon_five_budget_five.json'),
                    ('all_five_color_eight.py','all_five_color_eight.json'),
                    ('screen_five_four.py','screen_five_four.jsonl'),
                    ('extend_finite_five_four.py','extend_finite_five_four.jsonl'),
                    ('five_four_local_screen.py','five_four_local_screen.jsonl')]:
                output([sys.executable,str(base/src)],d/dst);require(d/dst,base/dst)
        r=[json.loads(line) for line in (base/'screen_five_four.jsonl').read_text().splitlines()]
        # The sole omitted open word, 311, has no two- or three-class
        # partition making each of its labels wholly internal or external.
        from five_four_local_screen import flags
        roots=[a for a in r if a['retained_nonfinite_loci'] and flags(tuple(a['word']),3)]
        (d/'roots').write_text(''.join(str(a['class_id'])+' '+''.join(map(str,a['word']))+'\n' for a in roots))
        require(d/'roots',base/'extend_eight_word_roots.txt')
        assert len(roots)==22
        for src in ['extend_eight_words','canonical_eight_words','eight_word_gram']:
            subprocess.run(['g++','-O3','-std=c++20',str(base/(src+'.cpp')),'-o',str(d/src)],check=True)
        output([str(d/'extend_eight_words'),str(d/'roots'),'8','-1',str(d/'raw')],d/'stats')
        require(d/'stats',base/'extend_eight_words_stats.txt')
        n=sum(1 for _ in (d/'raw').open())
        assert n==449994 and digest(d/'raw')=='b48ce59f8d3c550adf64af805bf8ddefeec76d3a861bd4cec3fcb652255a76d0'
        subprocess.run([str(d/'canonical_eight_words'),str(d/'raw'),str(d/'canon')],check=True)
        require(d/'canon',base/'canonical_eight_words.txt')
        subprocess.run([str(d/'eight_word_gram'),str(d/'canon'),str(d/'gram')],check=True)
        require(d/'gram',base/'eight_gram_pivots.txt')
        output([sys.executable,str(base/'eight_gram_exact.py'),str(d/'gram')],d/'exact')
        require(d/'exact',base/'eight_gram_exact.jsonl')
        output([sys.executable,str(base/'eight_gram_finalize.py'),str(d/'gram'),str(d/'exact')],d/'result')
        require(d/'result',base/'eight_gram_result.json')
        print(json.dumps({'outcome':'pass','prerequisites_replayed':args.all,'five_site_roots':len(roots),'rooted_eight_words':n,'gram':json.loads((d/'result').read_text())},sort_keys=True))
if __name__=='__main__':main()
