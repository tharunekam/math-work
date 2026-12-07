function weakSixSystem(n){
 const ids=new Map(),clauses=[],id=(tag,...p)=>{const k=tag+p.join(',');if(!ids.has(k))ids.set(k,ids.size+1);return ids.get(k)};
 const O=(a,b,c)=>id('o',a,b,c),U=(a,c,d)=>id('u',a,c,d),V=(a,c,d)=>id('v',a,c,d),W=(a,d,e)=>id('w',a,d,e),Z=(a,d,e)=>id('z',a,d,e);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)O(a,b,c);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){clauses.push([-O(a,b,c),-O(b,c,d),U(a,c,d)],[O(a,b,c),O(b,c,d),V(a,c,d)])}
 for(let a=0;a<n;a++)for(let c=a+2;c<n;c++)for(let d=c+1;d<n;d++){
  const u=U(a,c,d),v=V(a,c,d),choice=id('m',a,d);clauses.push([-u,choice],[-v,-choice]);
  for(let e=d+1;e<n;e++)clauses.push([-u,-O(c,d,e),W(a,d,e)],[-v,O(c,d,e),Z(a,d,e)]);
 }
 for(let a=0;a<n;a++)for(let d=a+3;d<n;d++)for(let e=d+1;e<n;e++){
  const w=W(a,d,e),z=Z(a,d,e);for(let b=a+1;b<e;b++)clauses.push([-w,O(a,b,e)],[-z,-O(a,b,e)]);
  for(let f=e+1;f<n;f++)clauses.push([-w,-O(d,e,f)],[-z,O(d,e,f)]);
 }
 return {vars:ids.size,clauses,ids};
}
function weakWords(n){
 const m=n-2,mask=(1<<m)-1;const all=[],reps=[];const reversed=w=>{let v=0;for(let j=0;j<m;j++)v=v*2+(w>>j&1);return v};
 for(let w=0;w<=mask;w++){let prev=-1,run=0,ok=true;for(let j=0;j<m;j++){let b=(w>>j)&1;run=b===prev?run+1:1;prev=b;if(run>=4){ok=false;break}}if(!ok)continue;all.push(w);
  const v=reversed(w);if(w===Math.min(w,v,mask^w,mask^v))reps.push(w);
 }return {all,reps}
}
function weakCount(n,table){
 const set=(k,fn)=>{const t=[];function pick(start){if(t.length===k){fn(t);return}for(let i=start;i<=n-k+t.length;i++){t.push(i);pick(i+1);t.pop()}}pick(0)};
 const ids=new Map;let index=0;set(3,t=>ids.set(t.join(','),table[index++]));if(index!==table.length)throw Error('table length');
 const by=new Map;for(const k of [2,3,4,5,6])set(k,t=>{let p=true,q=true;for(let j=0;j+2<k;j++){const v=ids.get(t.slice(j,j+3).join(','));if(v==='1')q=false;else if(v==='0')p=false;else throw Error('nonbinary')}const e=t[0]+','+t.at(-1);for(const [sg,good]of [['p',p],['n',q]])if(good){const key=[k,sg,e].join('/');by.set(key,(by.get(key)||0)+1)}});
 const profile=Array(5).fill(0);for(let i=2;i<=6;i++)for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const e=a+','+b;profile[i-2]+=(by.get(i+'/p/'+e)||0)*(by.get((8-i)+'/n/'+e)||0)}return profile;
}
function weakCheck(C,ww,i,cap,solveCNF,verifyRUP){const w=ww[i],n=17,u=Array.from({length:15},(_,j)=>{const x=C.ids.get('o'+[j,j+1,j+2].join(','));return w>>j&1?x:-x});const z=solveCNF(C.vars,C.clauses,u,cap,17+i);if(z.unsat){const work=verifyRUP(C.vars,C.clauses,u,z.proof);return [w,true,z.conflicts,z.decisions,work]}if(z.unsat===false){const table=z.assignment.slice(1,681).map(v=>v>0?'1':'0').join(''),profile=weakCount(n,table);if(profile.some(x=>x!==0))throw Error('invalid candidate');return [w,false,z.conflicts,z.decisions,table,profile]}return [w,null,z.conflicts,z.decisions]}

export { weakSixSystem, weakWords, weakCount, weakCheck };
