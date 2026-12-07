function validateCells(groups,reg,deg,p,h,dual) {
 const vars=[];
 function choose(n,k){if(k<0||k>n)return 0;let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return v;}
 function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
 function mult(g,t){return g.reduce((a,v,i)=>a*choose(v,t[i]),1);}
 let den=1;function lcm(n){if(n)den=den*n/gcd(den,n);}
 function enumerate(cap,total,visit){function rec(i,v,rem){if(i===cap.length){if(rem===0)visit(v);return;}for(let a=0;a<=Math.min(cap[i],rem);a++)rec(i+1,[...v,a],rem-a);}rec(0,[],total);}
 enumerate(groups,3,t=>{let m=mult(groups,t);vars.push({t,max:m});lcm(m);});
 for(let c=0;c<groups.length;c++)enumerate(groups.map((v,j)=>v-(j===c)),deg[c],o=>{if(c===0&&o.some((x,j)=>x!==(reg[j]===1?groups[j]:0))||c!==0&&o[0]!==Number(reg[c]===2))return;vars.push({c,d:deg[c],o,max:groups[c]});});
 for(let i=0;i<groups.length;i++)for(let j=0;j<groups.length;j++)lcm(groups[i]*(groups[j]-(i===j))); const boundsE=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405],bound7={10:68,11:96,12:130,13:171,14:217,15:272,16:334,17:404},bound8={9:36,10:62,11:91,12:126,13:168,14:214,15:269,16:333,17:404};
 const boundF={8:34,10:70,11:95,12:124,13:160,14:203,15:253,16:311,17:377},boundT={9:48,10:66,11:90,12:120,13:156,14:198,15:247,16:304,17:369},boundG={11:195,12:260,13:331,14:420,15:523,16:643};
 const cells=vars.filter(v=>v.t);function fork(v,t){if(v.t)return 0;const u=t.slice();u[v.c]--;return mult(v.o,u);}
 const per=Array(vars.length).fill(0n);let right=0n;
 for(const [label,weight] of dual){if(!Number.isSafeInteger(weight)||weight<=0)throw Error('multiplier');let coef,bd,sign=1;
 const small=/^size([0-9])([+-])$/.exec(label),link=/^H([0-9,]+)$/.exec(label),op=/^opp([0-9])([0-9])$/.exec(label),degree=/^vertex([FG])([0-9])$/.exec(label),exchange=/^marked-exchange([0-9])([0-9])$/.exec(label),shape=/^([ETGF])([0-9,]+)$/.exec(label),mark=/^holePoint\/([0-9,]+)([<>])=([0-9]+)$/.exec(label),star=/^star4([0-9,]+)$/.exec(label);
 if(small){const k=Number(small[1]);bd=groups[k];sign=small[2]==='-'?-1:1;coef=v=>+(v.c===k);}
 else if(mark){let t=mark[1].split(',').map(Number);sign=mark[2]==='<'?1:-1;bd=+mark[3]-mult(groups,t);coef=v=>v.t?-Number(v.t.join(',')===mark[1]):-fork(v,t);}
 else if(star){let u=star[1].split(',').map(Number),count=mult(groups,u);if(u.reduce((s,t)=>s+t,0)!==4)throw Error('wrong four-set');bd=3*count;coef=v=>{if(v.t)return count*mult(u,v.t)/v.max;let t=u.slice();t[v.c]--;return 2*mult(v.o,t);};} else if(link){let t=link[1].split(',').map(Number);bd=mult(groups,t);coef=v=>v.t?+(v.t.join(',')===link[1]):fork(v,t);}
 else if(op){let a=Number(op[1]),b=Number(op[2]);bd=a===b?choose(groups[a],2):groups[a]*groups[b];coef=v=>v.t?0:(v.c===a?v.o[b]:0)+(a!==b&&v.c===b?v.o[a]:0);}
 else if(label.startsWith('centerP')){bd=p;sign=label.endsWith('-')?-1:1;coef=v=>v.t?v.t[0]:0;}
 else if(label.startsWith('centerH')){bd=h-120;sign=label.endsWith('-')?-1:1;coef=v=>v.t?-v.t[0]:-cells.reduce((s,t)=>s+t.t[0]*fork(v,t.t),0);}
 else if(degree){const c=Number(degree[2]),k=degree[1]==='G'?2:1;bd=-((k===2?137:65)+120)*groups[c];coef=v=>v.t?-(k+1)*v.t[c]:-cells.reduce((s,t)=>s+t.t[c]*fork(v,t.t),0);}
 else if(label.startsWith('Efull')){bd=404;sign=label.endsWith('-')?-1:1;coef=v=>+(!!v.t);}
 else if(label.startsWith('Afull')){bd=100;sign=label.endsWith('-')?-1:1;coef=v=>v.t?0:v.d;}
 else if(label.startsWith('forkfull')){bd=248;sign=label.endsWith('-')?-1:1;coef=v=>v.t?0:choose(v.d,2);}
 else if(exchange){const i=Number(exchange[1]),j=Number(exchange[2]),q=groups[i]*(groups[j]-(i===j));bd=reg[i]>=2&&reg[j]===1?-2:0;
 coef=v=>v.t?v.t[j]/groups[j]-v.t[i]/groups[i]-v.t[i]*(v.t[j]-(i===j))/q:(v.c===j?v.d/groups[j]-v.o[i]/q:0);}
 else if(shape){const type=shape[1],u=shape[2].split(',').map(Number),m=u.reduce((a,b)=>a+b,0),k=u.reduce((s,t,j)=>s+(reg[j]===1?t:0),0),ec=type==='G'?2:1,hc=type==='E'?0:type==='T'?-2:-1;
 if(type==='E'){bd=boundsE[m];if(u[0]){bd=Math.min(bd,boundsE[m-1]+choose(m-1,2)-choose(k,2));if(k>=7&&bound7[m])bd=Math.min(bd,bound7[m]);if(k>=8&&bound8[m])bd=Math.min(bd,bound8[m]);}if(m===15)bd=Math.min(bd,272);if(m===16)bd=Math.min(bd,334);}else bd=({F:boundF,G:boundG,T:boundT})[type][m];
 bd-=hc*choose(m,3);coef=v=>v.t?(ec-hc)*mult(u,v.t)/v.max:-hc*cells.reduce((s,c)=>s+mult(u,c.t)*fork(v,c.t)/c.max,0);}
 else throw Error('unknown bound '+label);
 const B=den*bd;if(!Number.isSafeInteger(B))throw Error('row RHS');right+=BigInt(B*sign)*BigInt(weight);
 for(let j=0;j<vars.length;j++){const x=coef(vars[j])*den,rounded=Math.round(x);if(!Number.isSafeInteger(rounded)||Math.abs(x-rounded)>1e-6)throw Error('coefficient');per[j]+=BigInt(sign*rounded)*BigInt(weight);}
 }
 let lower=per.reduce((s,v,j)=>s+(v<0n?v*BigInt(vars[j].max):0n),0n);if(lower<=right)throw Error('no arithmetic contradiction');return String(lower-right);
}

const fs=require('fs'),cs=JSON.parse(fs.readFileSync(__dirname+'/certificates.json','utf8'));const expected=['1,0,0,1,1','1,0,1,0,1','1,0,1,1,0','1,0,2,0,0','1,1,0,0,1','1,1,0,1,0','1,1,1,0,0','1,2,0,0,0','split'];if(cs.length!==expected.length)throw Error('branch count');for(const [i,c] of cs.entries()){if(String(c.t)!==expected[i])throw Error('coverage');const s=c.t==='split',g=s?[1,8,4,1,2,1]:[1,8,4,1,3],r=s?[0,1,2,2,3,3]:[0,1,2,2,3],d=s?[8,6,5,6,6,6]:[8,6,5,6,6];for (const [l] of c.dual){if(!l.startsWith('holePoint/'))continue;let m=/^holePoint\/([\d,]+)[<>]=(\d+)$/.exec(l);if(!m)throw Error('hole mark');if(s){if(m[1].split(',')[0]!=='1'||+m[2]!==Number(m[1]==='1,0,0,0,2,0'))throw Error('bad refined mark');}else if(m[1]!==String(c.t)||m[2]!=='1')throw Error('bad mark');}const value=validateCells(g,r,d,70,1,c.dual);if(value!==c.gap)throw Error('gap');console.log(String(c.t),value);}
