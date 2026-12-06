from pathlib import Path
p=Path(__file__).resolve().parent;s=(p/'arc-filter.c').read_text()
s=s.replace('static int n, bound;','static int n, bound, holes, forkbound;\nstatic int numfork(int degree) {return degree*(degree-1)/2;}')
s=s.replace('if (sum<bound) return 0;','''if (sum<bound) return 0;
    int forks=0;
    for(int i=0;i<n;i++) forks+=numfork(pop(row[i]));
    if (forks<forkbound) return 0;''')
s=s.replace('best_a=0, best_b=0;','best_a=0, best_b=0, fork_loss=0;')
s=s.replace('if (sum-matching < bound) return 0;','''int ca=pop(row[i])-1, cb=pop(row[j])-1;
                fork_loss+=ca<cb?ca:cb;
                if (sum-matching < bound || forks-fork_loss < forkbound) return 0;''')
s=s.replace('if (argc!=3) return 2;','if (argc!=4) return 2;')
s=s.replace('n=atoi(argv[1]);bound=atoi(argv[2]);','n=atoi(argv[1]);bound=atoi(argv[2]);holes=atoi(argv[3]);')
s=s.replace('int t=0;','int t=0,ordinary=0;').replace("if(word[t]!='1') return 3;","if(word[t]!='1') return 3;\n            ordinary++;")
s=s.replace('int sum=0; parents++;','int sum=0; parents++; forkbound=t-ordinary-holes;')
(p/'joint-filter.c').write_text(s)
