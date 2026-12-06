"""Run the independent expanded matching/DP implementation with the integrated caps."""
import integrate_archive
from verify_hybrid_next import verify
import json
rows=json.load(open('archive_integrated_positive.json'))
assert {(r['parity'],tuple(r['U']),r['k']) for r in rows}=={(0,integrate_archive.U,19),(1,integrate_archive.U,20)}
n=sum(map(verify,rows));assert n==50
print('PASS: rows',n,'endpoints',n*32768)
