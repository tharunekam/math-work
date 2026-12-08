/* Exact integer replay of the capped/uncapped five-vertex link examples. */
function replay() {
 const labels=(n,k)=>Array.from({length:1<<n},(_,i)=>i).filter(x=>x.toString(2).replace(/0/g,"").length===k);
 const bd=(rs,cs)=>rs.map(r=>cs.map(c=>{const d=c^r;if((r&c)!==r||!d||(d&(d-1)))return 0;return ((c&(d-1)).toString(2).replace(/0/g,"").length%2)?-1:1;}));
 const mul=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,x,i)=>s+x*b[i][j],0)));
 const zero=a=>a.every(r=>r.every(x=>x===0));
 const rank=a=>{let b=a.map(r=>r.map(BigInt)),r=0;for(let j=0;j<b[0].length&&r<b.length;j++){let i=b.findIndex((v,k)=>k>=r&&v[j]!==0n);if(i<0)continue;[b[i],b[r]]=[b[r],b[i]];for(let k=r+1;k<b.length;k++){if(b[k][j]===0n)continue;let x=b[k][j],p=b[r][j];for(let l=j;l<b[k].length;l++)b[k][l]=p*b[k][l]-x*b[r][l];}r++;}return r;};
 const det=a=>{if(!a.length)return 1n;let b=a.map(r=>r.map(BigInt)),s=1n,d=1n;for(let j=0;j<b.length-1;j++){let i=b.findIndex((v,k)=>k>=j&&v[j]!==0n);if(i<0)return 0n;if(i!==j){[b[i],b[j]]=[b[j],b[i]];s=-s;}let p=b[j][j];for(let k=j+1;k<b.length;k++){for(let l=j+1;l<b.length;l++){let x=p*b[k][l]-b[k][j]*b[j][l];if(x%d!==0n)throw Error("nonexact division");b[k][l]=x/d;}b[k][j]=0n;}d=p;}return s*b.at(-1).at(-1);};
 const subsets=(n,k)=>labels(n,k).map(x=>Array.from({length:n},(_,i)=>i).filter(i=>x&(1<<i)));
 const unit=(a,rs,cs,r)=>{for(const i of subsets(rs.length,r))for(const j of subsets(cs.length,r)){let d=det(i.map(x=>j.map(y=>a[x][y])));if(d===1n||d===-1n)return {rows:i.map(x=>rs[x]),cols:j.map(x=>cs[x]),det:Number(d)};}throw Error("no unit minor");};
 const check=(omit)=>{
 const r=3,R=labels(5,2),M=labels(5,3),U=labels(5,4).filter(x=>x!==omit),G=M.filter(x=>(x&r)!==r),H=M.filter(x=>(x&r)===r);
 const A=bd(R,M),D=bd(M,U),AG=bd(R.filter(x=>x!==r),G),DH=bd(H,U);
 const active=U.filter((_,j)=>DH.some(row=>row[j]!==0)),inactive=U.filter(x=>!active.includes(x));
 const D0=bd(G,inactive),L=bd(H,active);
 const ra=rank(A),rd=rank(D),rg=rank(AG),rd0=rank(D0),rl=rank(L);
 if(!zero(mul(A,D))||!zero(mul(AG,D0))||ra+rd!==M.length)throw Error("pair not exact over Q");
 let out={omitted_upper:omit,selected_lower:r,middle:M,upper:U,G,H,active,inactive,rankA:ra,rankD:rd,rankAG:rg,rankD0:rd0,rankLink:rl,link_cycle_rank:active.length-rl,residual_homology_rank:G.length-rg-rd0,unit_D:unit(D,M,U,rd),unit_D0:unit(D0,G,inactive,rd0),unit_link:unit(L,H,active,rl)};
 if(omit===null){const E=bd(U,[31]);if(!zero(mul(D,E))||rank(E)+rd!==U.length)throw Error("next boundary not exact");out.cap_coefficients=active.map(x=>E[U.indexOf(x)][0]);out.unit_E=unit(E,U,[31],1);}
 return out;
 };
 const full=check(null),uncapped=check(30);
 if(full.residual_homology_rank!==0||uncapped.residual_homology_rank!==1||full.link_cycle_rank!==1||uncapped.link_cycle_rank!==1)throw Error("unexpected rank");
 return {encoding:"bitmask faces on 0..4",algorithm:"signed incidence, integer fraction-free rank, Bareiss determinants, explicit unit minors",full,uncapped};
}
console.log(JSON.stringify(replay(),null,2));
