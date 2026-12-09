'use strict';
function gcd(a,b){for(a=Math.abs(a),b=Math.abs(b);b;){const r=a%b;a=b;b=r;}return a;}
function clip(v){if(!v.every(Number.isSafeInteger))throw Error('unsafe integer elimination');const g=v.reduce(gcd,0),r=g>1?v.map(x=>x/g):v;if(r.some(x=>Math.abs(x)>2**24))throw Error('coefficient multiplication bound');return r;}
function boards(pins,rank){
 const n=pins.length,outputs=new Map(),bad=[];
 for(let k=1;k<=n;k++){
  function visit(seq,a,b){
   if(seq.length<n){if(a<k)visit([...seq,a],a+1,b);if(b<n)visit([...seq,b],a,b+1);return;}
   const rows=[],arcs=new Map(),pos=Array(n);seq.forEach((x,i)=>pos[x]=i);
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const c=rank[pins[i]][pins[j]],major=i<k&&j>=k&&pos[j]>pos[i],f=major?-1:1,row=Array(n).fill(0);
    if(i)row[i-1]-=f;row[j-1]+=f;row[n-1]=major?1:0;
    if(arcs.has(c))rows.push(row.map((v,l)=>v-arcs.get(c)[l]));else arcs.set(c,row);
   }
   let rr=0;const piv=[];
   for(let j=0;j<n-1;j++){
    const t=rows.findIndex((r,i)=>i>=rr&&r[j]);if(t<0)continue;
    [rows[rr],rows[t]]=[rows[t],rows[rr]];
    for(let i=0;i<rows.length;i++)if(i!==rr&&rows[i][j]){const aa=rows[rr][j],bb=rows[i][j];rows[i]=clip(rows[i].map((v,l)=>aa*v-bb*rows[rr][l]));}
    piv.push(j);rr++;
   }
   if(rows.slice(rr).some(r=>r[n-1]))return;
   const ineq=[];const line=(terms,c=0)=>{const a=Array(n).fill(0);a[n-1]=c;for(const [i,v]of terms)if(i)a[i-1]+=v;return a;};
   for(let j=1;j<n;j++)ineq.push([line([[j,1],[j-1,-1]]),true]);ineq.push([line([[n-1,-1]],1),true]);
   for(let j=1;j<n;j++)ineq.push([j<k?line([[j,-2]],1):line([[j,2]],-1),false]);
   for(let j=1;j<n;j++){const a=seq[j-1],b=seq[j];ineq.push([line([[b,2],[a,-2]],(a>=k?1:0)-(b>=k?1:0)),false]);}
   const cc=[...arcs.keys()].sort((a,b)=>a-b);for(let j=1;j<cc.length;j++){const a=arcs.get(cc[j-1]),b=arcs.get(cc[j]);ineq.push([b.map((v,i)=>v-a[i]),true]);}
   for(let j=0;j<rr;j++){const p=piv[j],a=rows[j][p],sgn=Math.sign(a);for(const e of ineq)if(e[0][p]){const b=e[0][p];e[0]=clip(e[0].map((v,i)=>sgn*(a*v-b*rows[j][i])));}}
   if(ineq.some(([r,s])=>r.slice(0,-1).every(x=>!x)&&(r.at(-1)<0||(s&&!r.at(-1)))))return;
   if(rr!==n-1){bad.push([k,seq,rr]);return;}
   let den=1;for(let j=0;j<rr;j++){const v=Math.abs(rows[j][j]);den=den/gcd(den,v)*v;if(!Number.isSafeInteger(den)||den>2**24)throw Error('angle denominator bound');}
   const nums=[0,...rows.slice(0,rr).map((r,j)=>-r[n-1]*(den/r[j]))];
   const gg=nums.reduce(gcd,den),code=[den/gg,...nums.map(x=>x/gg)];outputs.set(code.join(','),code);
  }visit([0],1,k);
 }return {fixed:[...outputs.values()],free:bad};
}
module.exports={boards};