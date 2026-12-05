from range import Field,cases
import sys
for n in sorted({n for n,s,t in cases(int(sys.argv[1]))}):
    F=Field(n)
    for m,s,t in cases(int(sys.argv[1])):
        if m==n:
            print(n,s,t,F.mod,pow((1<<s)+1,-1,F.N),F.w,flush=True)
