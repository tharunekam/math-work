import math
import subprocess
import sys
from collections import defaultdict
lim=180
native=subprocess.run([sys.argv[1],str(lim)],check=True,text=True,capture_output=True)
rows={};models=marks=0
for c in range(3,lim+1):
    for a in range(1,(c+1)//2):
        b=c-a
        if a>=b or math.gcd(a,b)!=1:continue
        found=[]
        for x in range(1,c):
            val=(1+a*x)*(1+b*x)*(1+c*x);y=math.isqrt(val)
            if y*y==val:found.append((x,y))
        marks+=len(found);models+=bool(found)
        if len(found)>=2:rows[a,b]=found
actual={}
for row in native.stdout.splitlines():
    a,b,*xs=row.split();actual[int(a),int(b)]=[tuple(map(int,x.split(':'))) for x in xs]
assert actual==rows
words=native.stderr.split()
assert int(words[words.index("models")+1])==models and int(words[words.index("marks")+1])==marks
print(lim,models,marks,len(rows))
