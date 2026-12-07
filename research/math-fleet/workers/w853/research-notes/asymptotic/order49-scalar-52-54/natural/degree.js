'use strict';
function bipartiteCatalogue(k){
 const factorial=[1];for(let i=1;i<=k;i++)factorial[i]=factorial[i-1]*i;if(!Number.isSafeInteger(factorial[k]))throw Error('excess degree');
 function parts(sum,lim,sofar,out){if(sum===0){out.push(sofar.slice());return;}for(let x=Math.min(lim,sum);x>=2;x--){sofar.push(x);parts(sum-x,x,sofar,out);sofar.pop();}}
 function columnPerms(b){const v=[],out=[],taken=Array(b.length).fill(false);function go(){if(v.length===b.length){out.push(v.slice());return;}for(let j=0;j<b.length;j++)if(!taken[j]&&b[j]===b[v.length]){taken[j]=true;v.push(j);go();v.pop();taken[j]=false;}}go();return out;}
 const shapes=[],degrees=[];parts(k,k,[],degrees);
 for(const a of degrees)for(const b of degrees){const seen=new Set(),perms=columnPerms(b),rr=a.length,ss=b.length,mat=Array.from({length:rr},()=>Array(ss).fill(0)),rest=b.slice(),base=k+1;
  function code(row,perm){let c=0;for(const j of perm)c=c*base+row[j];return c;}
  function key(codes){return codes.slice().sort((x,y)=>x-y).join('/');}
  const rawIds=Array.from({length:ss},(_,i)=>i),last=[];
  function record(){const codes=mat.map(r=>code(r,rawIds)),raw=key(codes);if(seen.has(raw))return;let autCols=0;
   for(const perm of perms){const s=key(mat.map(r=>code(r,perm)));seen.add(s);if(s===raw)autCols++;}
   const freq=new Map();for(const c of codes)freq.set(c,(freq.get(c)||0)+1);let den=autCols;for(const count of freq.values())den*=factorial[count];for(const row of mat)for(const z of row)den*=factorial[z];
   if(!Number.isSafeInteger(den)||factorial[k]%den)throw Error('edge orbit');
   let coef=factorial[k]/den*((rr+ss)%2?-1:1);for(const d of [...a,...b])coef*=factorial[d-1];if(!Number.isSafeInteger(coef))throw Error('large orbit');
   shapes.push({table:mat.map(r=>r.slice()),coefficient:coef});
  }
  function rows(i){if(i===rr){if(rest.every(x=>x===0))record();return;}
   function cols(j,left){if(j===ss){if(left!==0)return;const n=code(mat[i],rawIds);if(i&&a[i]===a[i-1]&&n<last[i-1])return;last[i]=n;rows(i+1);return;}
    const hi=Math.min(rest[j],left),lo=j===ss-1?left:0;for(let x=lo;x<=hi;x++){mat[i][j]=x;rest[j]-=x;cols(j+1,left-x);rest[j]+=x;}
   }cols(0,a[i]);}rows(0);
 }return shapes;
}
function exactHom(table,n,powers){const r=table.length,c=table[0].length,vertices=Array.from({length:r+c},(_,i)=>i),factors=[];for(let i=0;i<r;i++)for(let j=0;j<c;j++)if(table[i][j])factors.push({vars:[i,r+j],values:powers[table[i][j]]});
 let scalar=1n,width=0;while(vertices.length){let pick=-1,min=Infinity,neighbors=null,inc=null;for(const v of vertices){const list=factors.filter(F=>F.vars.includes(v)),ng=[...new Set(list.flatMap(F=>F.vars).filter(x=>x!==v))].sort((a,b)=>a-b);if(ng.length<min){pick=v;min=ng.length;neighbors=ng;inc=list;}}
  if(min>5)throw Error('width too large');width=Math.max(width,min);
  const uniq=[...neighbors,pick];const prepared=inc.map(F=>{let strides=uniq.map(()=>0);for(let i=0;i<F.vars.length;i++)strides[uniq.indexOf(F.vars[i])]=n**(F.vars.length-1-i);return {strides,values:F.values};});
  const size=n**min,arr=Array(size);const pos=Array(prepared.length);
  for(let j=0;j<size;j++){for(let h=0;h<prepared.length;h++){const T=prepared[h];let z=j,l=0;for(let i=min-1;i>=0;i--){const d=z%n;z=(z-d)/n;l+=d*T.strides[i];}pos[h]=l;}
   let sum=0n;for(let a=0;a<n;a++){let u=1n;for(let h=0;h<prepared.length;h++)u*=prepared[h].values[pos[h]+a*prepared[h].strides[min]];sum+=u;}arr[j]=sum;}
  for(const f of inc)factors.splice(factors.indexOf(f),1);vertices.splice(vertices.indexOf(pick),1);
  if(min)factors.push({vars:neighbors,values:arr});else scalar*=arr[0];
 }
 return {total:scalar,width};
}
function coefficient(n,k,mat,den,errNum=0n,errDen=1n){
 const N=BigInt(n);let peak=0n;const p=[null],flat=mat.flat();for(const y of flat){const a=y<0n?-y:y;if(a>peak)peak=a;}
 for(let a=1;a<=k;a++)p[a]=flat.map(x=>x**BigInt(a));
 const cat=bipartiteCatalogue(k);let numerator=0n,errWeight=0n,width=0;for(const g of cat){const z=exactHom(g.table,n,p),mul=BigInt(g.coefficient);numerator+=mul*z.total;width=Math.max(width,z.width);errWeight+=(mul<0n?-mul:mul)*N**BigInt(g.table.length+g.table[0].length);}
 let fact=1n,fall=1n;for(let i=1;i<=k;i++){fact*=BigInt(i);fall*=BigInt(n-i+1);}
 const fac=N**BigInt(k),fden=fall*fact,sign=k%2?-1n:1n;
 const num=sign*fac*numerator,exactDen=fden*den**BigInt(k),errN=fac*errWeight*BigInt(k)*errNum*(peak*errDen+errNum*den)**BigInt(k-1),errD=fden*errDen*(den*errDen)**BigInt(k-1);
 const U=10n**12n,fl=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y);return {k,width,graphs:cat.length,lo:String(fl(U*(num*errD-errN*exactDen),exactDen*errD)),hi:String(-fl(-U*(num*errD+errN*exactDen),exactDen*errD))};
}
module.exports={coefficient,bipartiteCatalogue};
