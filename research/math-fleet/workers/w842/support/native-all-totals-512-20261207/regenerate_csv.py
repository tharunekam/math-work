import math
from pathlib import Path
E=11999742
lines=['ratio,upper,field,lastWitness,method,parameter']
def prime(n):return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
while E>=7998339:
    q=(E-3)//608
    while not prime(q): q-=1
    z=E-q//5-3
    lines.append(f'512,{E},{q},{z},rough,607')
    E=z+1
Path('all-totals-512.csv').write_text('\n'.join(lines)+'\n')
