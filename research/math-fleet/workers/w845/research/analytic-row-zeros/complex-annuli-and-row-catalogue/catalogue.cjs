'use strict'
const den=1000000n,radii=[574922,693000,780408,751200,809957,787305,762833,786400,764400],depth=12
function next(signs,t){
 const n=signs.length;let v=4n**BigInt(n)*BigInt(signs[n-1])
 for(let j=1;j<n;j++)v-=t[j]*t[n-j]
 if(v%2n)throw Error('coefficient divisibility');return v/2n
}
function run(k,R){
 const prefix=[],cnt=Array(depth+1).fill(0);let square=0,real=0,union=0
 const r=BigInt(R),x=r*r,d=den*den,z=16n*d,pw=[1n],pp=[1n]
 for(let j=1;j<=depth;j++){pw[j]=pw[j-1]*z;pp[j]=pp[j-1]*x}
 const grid=Array.from({length:40},(_,i)=>BigInt(50+i)).filter(p=>10000n*p<r),gp=grid.map(p=>Array.from({length:depth+2},(_,j)=>p**BigInt(j)))
 function go(w,t,v,plus,minus,sq0,real0){
  const j=w.length,sq=sq0||(d-x)*v*v>d*pw[j]*pw[j],rr=real0||grid.some((p,i)=>(100n-p)*(plus[i]<minus[i]?plus[i]:minus[i])+gp[i][j+1]<=0n)
  if((sq||rr)&&!sq0&&!real0){prefix.push(w.map(v=>v===1?'+':'-').join(''));cnt[j]++}
  if(j===depth){if(sq)square++;if(rr)real++;if(sq||rr)union++;return}
  for(const a of [-1,1]){const wa=[...w,a],b=next(wa,t),u=plus.map((v,i)=>100n*v+BigInt(a)*gp[i][j+1]),v2=minus.map((v,i)=>100n*v+BigInt((j+1)%2?-a:a)*gp[i][j+1]);go(wa,[...t,b],v*z+b*b*pp[j+1],u,v2,sq,rr)}
 }
 go([],[1n],1n,grid.map(()=>1n),grid.map(()=>1n),false,false)
 if(prefix.reduce((v,w)=>v+2**(depth-w.length),0)!==union)throw Error('coverage')
 let ex=null,t=[1n],v=1n,zpow=1n,xpow=1n
 for(let n=1;n<=80;n++){const w=Array.from({length:n},(_,j)=>j<3?-1:1),b=next(w,t);t.push(b);zpow*=z;xpow*=x;v=v*z+b*b*xpow;if((d-x)*v*v>d*zpow*zpow){ex=n;break}}
 return {row:k,radius_millionths:R,words_excluded:union,real_grid_excluded:real,square_root_excluded:square,additional_beyond_real_grid:union-real,minimal_by_length:cnt.map((n,j)=>[j,n]).filter(x=>x[1]),first_length_for_three_minus_then_plus:ex,minimal_words:prefix}
}
const rows=radii.map((R,i)=>run(i+1,R))
console.log(JSON.stringify(rows.map(x=>process.argv.includes('--words')?x:Object.fromEntries(Object.entries(x).filter(([k])=>k!=='minimal_words'))),null,2))
