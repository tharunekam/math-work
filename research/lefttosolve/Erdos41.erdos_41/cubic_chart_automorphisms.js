'use strict';
// Exhaust normalized full-chart maps by propagating moment coordinates over F_p.
function field(p,n) {
  const q=p**n, mod=x=>((x%p)+p)%p;
  const digits=Array.from({length:q},(_,x)=>Array.from({length:n},(_,j)=>Math.floor(x/p**j)%p));
  const pack=v=>v.reduce((s,a,i)=>s+mod(a)*p**i,0);
  let poly=Array(n).fill(0);
  if(n>1){
    let found=false;
    for(let f=1;f<q&&!found;f++){
      poly=digits[f];
      // For degree two and three a polynomial is irreducible iff it has no base-field root.
      found=Array.from({length:p},(_,x)=>x).every(x=>mod(x**n+poly.reduce((s,a,i)=>s+a*x**i,0))!==0);
      if(found&&n===4){for(let a=0;a<p&&found;a++)for(let b=0;b<p&&found;b++){let v=[...poly,1];for(let i=4;i>=2;i--){v[i-1]-=a*v[i];v[i-2]-=b*v[i]}if(mod(v[0])===0&&mod(v[1])===0)found=false;}}
    }
    if(!found||n>4)throw Error('unimplemented extension');
  }
  const add=Array.from({length:q},()=>Array(q)),mul=Array.from({length:q},()=>Array(q));
  for(let x=0;x<q;x++)for(let y=0;y<q;y++){
    add[x][y]=pack(digits[x].map((v,i)=>v+digits[y][i]));
    const z=Array(2*n-1).fill(0);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)z[i+j]+=digits[x][i]*digits[y][j];
    for(let d=2*n-2;d>=n;d--)for(let i=0;i<n;i++)z[d-n+i]-=z[d]*poly[i];
    mul[x][y]=pack(z.slice(0,n));
  }
  const pow=(x,d)=>{let a=1;while(d){if(d%2)a=mul[a][x];x=mul[x][x];d=Math.floor(d/2);}return a;};
  const neg=x=>mul[p-1][x];
  return {p,n,q,poly,add,mul,pow,neg};
}

function audit(p,n,limit=300000000){
 const F=field(p,n),{q,add,mul,pow}=F,mod=x=>(x%p+p)%p;
 const digits=x=>Array.from({length:n},(_,j)=>Math.floor(x/p**j)%p);
 const vectors=Array.from({length:q},(_,x)=>[1,...digits(x),...digits(pow(x,2)),...digits(pow(x,3))]);
 function spans(ids){
  const rows=[];
  for(let k=0;k<ids.length;k++){
   const v=vectors[ids[k]].slice(),c=Array(ids.length).fill(0);c[k]=1;
   for(const [j,w,b] of rows){const a=v[j];for(let l=0;l<v.length;l++)v[l]=mod(v[l]-a*w[l]);for(let l=0;l<c.length;l++)c[l]=mod(c[l]-a*b[l]);}
   const j=v.findIndex(x=>x!==0);if(j<0)throw Error('dependent root coordinate');let inv=1;while(inv*v[j]%p!==1)inv++;
   for(let l=0;l<v.length;l++)v[l]=v[l]*inv%p;for(let l=0;l<c.length;l++)c[l]=c[l]*inv%p;rows.push([j,v,c]);
  }
  return vectors.map(w=>{
   const v=w.slice(),c=Array(ids.length).fill(0);for(const [j,t,b] of rows){const a=v[j];for(let l=0;l<v.length;l++)v[l]=mod(v[l]-a*t[l]);for(let l=0;l<c.length;l++)c[l]=mod(c[l]+a*b[l]);}return v.some(x=>x!==0)?null:c;
  });
 }
 let ids=[0,1],old=spans(ids),plan=[];
 while(old.some(x=>x===null)){
   let winner=-1,best=-1,view=null;
   for(let i=0;i<q;i++)if(!old[i]){let v=spans([...ids,i]);let num=v.filter(Boolean).length;if(num>best){best=num;winner=i;view=v;}}
   ids.push(winner);plan.push({new_site:winner,checks:view.map((c,y)=>(c&&!old[y]&&y!==winner)?[y,c]:null).filter(Boolean)});old=view;
 }
 let sites=[0,1],found=0,noninjective=0,visits=0;
 function go(at){
  if(at===plan.length){found++;const assigned=old.map(c=>c.reduce((a,k,i)=>add[a][mul[k][sites[i]]],0));if(new Set(assigned).size!==q)noninjective++;return;}
  const step=plan[at];for(let x=0;x<q;x++){
   if(++visits>limit)throw Error('visit budget at '+[p,n,at]);sites.push(x);
   let ok=true;for(const [y,c] of step.checks){let a=0,b=0,e=0;for(let i=0;i<c.length;i++)if(c[i]){let z=sites[i];a=add[a][mul[c[i]][z]];b=add[b][mul[c[i]][mul[z][z]]];e=add[e][mul[c[i]][mul[mul[z][z]][z]]];}if(mul[a][a]!==b||mul[mul[a][a]][a]!==e){ok=false;break;}}
   if(ok)go(at+1);sites.pop();
  }
 }
 go(0);const expected=q===5?6:n;if(found!==expected||noninjective)throw Error('normalization mismatch at '+[p,n]);
 return {p,n,q,chosen_basis:ids,propagated_new_checks:plan.map(x=>x.checks.length),tested_nodes:visits,normalized_maps:found,normalized_noninjective:noninjective,automorphisms:q*(q-1)*found};
}
function run(){return [[5,1],[7,1],[11,1],[13,1],[17,1],[5,2],[7,2]].map(x=>audit(...x))}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
