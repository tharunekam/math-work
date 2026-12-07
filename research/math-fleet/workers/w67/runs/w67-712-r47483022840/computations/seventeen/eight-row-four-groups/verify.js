function validateProfile(key,dual) {
 const [b,ld,li,p,h]=key,n=17,groups=[1,8,8-b,b],low=[0,ld,li,4-ld-li],vars=[];
 function choose(n,k){if(k<0||k>n)return 0;let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return v;}
 function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
 function mult(g,t){return g.reduce((a,v,i)=>a*choose(v,t[i]),1);}
 let den=1;function lcm(n){if(n)den=den*n/gcd(den,n);}
 for(let a=0;a<=1;a++)for(let x=0;x<=3-a;x++)for(let y=0;y<=3-a-x;y++){let t=[a,x,y,3-a-x-y],m=mult(groups,t);if(m){vars.push({t,max:m});lcm(m);}}
 for(let c=0;c<4;c++)for(let d of [5,6,8]){if((c===0)!==(d===8))continue;let upper=c===0?1:d===5?low[c]:groups[c]-low[c];if(!upper)continue;
 for(let o0=0;o0<=1;o0++)for(let o1=0;o1<=8;o1++)for(let o2=0;o2<=groups[2];o2++){let o=[o0,o1,o2,d-o0-o1-o2];if(o.some((v,j)=>v<0||v>groups[j]-(j===c)))continue;
 if(c===0&&o1!==8||c!==0&&o0!==Number(c===2))continue;vars.push({c,d,o,max:upper});}}
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)lcm(groups[i]*(groups[j]-(i===j)));
 const boundsE=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405],bound7={10:68,11:96,12:130,13:171,14:217,15:272,16:334,17:404},bound8={9:36,10:62,11:91,12:126,13:168,14:214,15:269,16:333,17:404};
 const boundF={8:34,10:70,11:95,12:124,13:160,14:203,15:253,16:311,17:377},boundT={9:48,10:66,11:90,12:120,13:156,14:198,15:247,16:304,17:369},boundG={11:195,12:260,13:331,14:420,15:523,16:643};
 const cells=vars.filter(v=>v.t);function fork(v,t){if(v.t)return 0;const u=t.slice();u[v.c]--;return mult(v.o,u);}
 const per=Array(vars.length).fill(0n);let right=0n;
 for(const [label,weight] of dual){if(!Number.isSafeInteger(weight)||weight<=0)throw Error('multiplier');let coef,bd,sign=1;
 const small=/^(size|low)([0-3])([+-])$/.exec(label),link=/^H([0-3],[0-3],[0-3],[0-3])$/.exec(label),op=/^opp([0-3])([0-3])$/.exec(label),degree=/^vertexG([0-3])$/.exec(label),exchange=/^marked-exchange([0-3])([0-3])$/.exec(label),shape=/^([ETGF])([0-9]+,[0-9]+,[0-9]+,[0-9]+)$/.exec(label);
 if(small){const k=Number(small[2]);bd=small[1]==='size'?groups[k]:low[k];sign=small[3]==='-'?-1:1;coef=v=>+(v.c===k&&(small[1]==='size'||v.d===5));}
 else if(link){let t=link[1].split(',').map(Number);bd=mult(groups,t);coef=v=>v.t?+(v.t.join(',')===link[1]):fork(v,t);}
 else if(op){let a=Number(op[1]),b=Number(op[2]);bd=a===b?choose(groups[a],2):groups[a]*groups[b];coef=v=>v.t?0:(v.c===a?v.o[b]:0)+(a!==b&&v.c===b?v.o[a]:0);}
 else if(label.startsWith('centerP')){bd=p;sign=label.endsWith('-')?-1:1;coef=v=>v.t?v.t[0]:0;}
 else if(label.startsWith('centerH')){bd=h-120;sign=label.endsWith('-')?-1:1;coef=v=>v.t?-v.t[0]:-cells.reduce((s,t)=>s+t.t[0]*fork(v,t.t),0);}
 else if(degree){const c=Number(degree[1]);bd=-(137+120)*groups[c];coef=v=>v.t?-3*v.t[c]:-cells.reduce((s,t)=>s+t.t[c]*fork(v,t.t),0);}
 else if(label.startsWith('Efull')){bd=404;sign=label.endsWith('-')?-1:1;coef=v=>+(!!v.t);}
 else if(label.startsWith('Afull')){bd=100;sign=label.endsWith('-')?-1:1;coef=v=>v.t?0:v.d;}
 else if(label.startsWith('forkfull')){bd=248;sign=label.endsWith('-')?-1:1;coef=v=>v.t?0:choose(v.d,2);}
 else if(exchange){const i=Number(exchange[1]),j=Number(exchange[2]),q=groups[i]*(groups[j]-(i===j));bd=i>=2&&j===1?-2:0;
 coef=v=>v.t?v.t[j]/groups[j]-v.t[i]/groups[i]-v.t[i]*(v.t[j]-(i===j))/q:(v.c===j?v.d/groups[j]-v.o[i]/q:0);}
 else if(shape){const type=shape[1],u=shape[2].split(',').map(Number),m=u.reduce((a,b)=>a+b,0),k=u[1],ec=type==='G'?2:1,hc=type==='E'?0:type==='T'?-2:-1;
 if(type==='E'){bd=boundsE[m];if(u[0]){bd=Math.min(bd,boundsE[m-1]+choose(m-1,2)-choose(k,2));if(k>=7&&bound7[m])bd=Math.min(bd,bound7[m]);if(k>=8&&bound8[m])bd=Math.min(bd,bound8[m]);}if(m===15)bd=Math.min(bd,272);if(m===16)bd=Math.min(bd,334);}else bd=({F:boundF,G:boundG,T:boundT})[type][m];
 bd-=hc*choose(m,3);coef=v=>v.t?(ec-hc)*mult(u,v.t)/v.max:-hc*cells.reduce((s,c)=>s+mult(u,c.t)*fork(v,c.t)/c.max,0);}
 else throw Error('unknown bound '+label);
 const B=den*bd;if(!Number.isSafeInteger(B))throw Error('row RHS');right+=BigInt(B*sign)*BigInt(weight);
 for(let j=0;j<vars.length;j++){const x=coef(vars[j])*den,rounded=Math.round(x);if(!Number.isSafeInteger(rounded)||Math.abs(x-rounded)>1e-6)throw Error('coefficient');per[j]+=BigInt(sign*rounded)*BigInt(weight);}
 }
 let lower=per.reduce((s,v,j)=>s+(v<0n?v*BigInt(vars[j].max):0n),0n);if(lower<=right)throw Error('no arithmetic contradiction '+key);return String(lower-right);
}

function candidateProfiles(){let out=[];for(let b=2;b<=8;b++)for(let λ=0;λ<=4;λ++)for(let μ=0;μ<=4-λ;μ++)for(let p=70;p<=72;p++){
 const incoming=8-b;if(μ>incoming||incoming-μ>8-(4-λ))continue;const h=92-p-5*incoming+μ;
 if(h>=0&&h<=p-65&&h<=2*p-137)out.push([b,λ,μ,p,h]);}return out;}
function verify(data){const live=new Set(candidateProfiles().map(k=>k.join(',')));if(live.size!==55)throw Error('profile count');
 for(const z of data){if(!live.delete(z.key.join(','))||validateProfile(z.key,z.dual)!==z.margin)throw Error('certificate mismatch');}
 return [...live].map(k=>k.split(',').map(Number));}
if(require.main===module)console.log(JSON.stringify(verify(require('./certificates.json')),null,2));