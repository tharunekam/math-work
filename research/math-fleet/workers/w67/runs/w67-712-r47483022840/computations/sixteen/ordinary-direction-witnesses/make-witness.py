from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'arc-filter.c').read_text()
a='static uint64_t parents, feasible, calls;';assert s.count(a)==1
s=s.replace(a,a+'\nstatic Bits answer[MAX];')
a='if (best_i<0) return 1;';assert s.count(a)==1
s=s.replace(a,'''if (best_i<0) {
        for(int i=0;i<n;i++) answer[i]=row[i];
        for(int i=0;i<n && sum>bound;i++) while(answer[i] && sum>bound) {
            answer[i]&=answer[i]-1; sum--;
        }
        return 1;
    }''')
a='if (solve(sum)) {feasible++; puts(word);}';assert s.count(a)==1
s=s.replace(a,'''if (solve(sum)) {
            feasible++; printf("%llu",(unsigned long long)(parents-1));
            for(int i=0;i<n;i++) printf("\\t%u",answer[i]);
            putchar('\\n');
        }''')
(p/'arc-witness.c').write_text(s)
