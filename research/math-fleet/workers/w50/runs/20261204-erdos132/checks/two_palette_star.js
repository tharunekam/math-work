// Exact reproducible finite-field and five-leaf checks.
function(){
 let rows=[];
 for(const [degree,mod] of [[1,[1]],[2,[1,0]],[3,[2,2,0]],[4,[2,1,0,0]]]){
  const q=3**degree,dig=Array.from({length:q},(_,n)=>Array.from({length:degree},(_,i)=>Math.floor(n/3**i)%3));
  const enc=d=>d.reduce((s,v,i)=>s+((v%3+3)%3)*3**i,0),A=(a,b)=>enc(dig[a].map((v,i)=>v+dig[b][i])),N=a=>enc(dig[a].map(v=>-v)),S=(a,b)=>A(a,N(b));
  const M=(a,b)=>{let v=Array(2*degree-1).fill(0);for(let i=0;i<degree;i++)for(let j=0;j<degree;j++)v[i+j]+=dig[a][i]*dig[b][j];for(let k=v.length-1;k>=degree;k--)for(let j=0;j<degree;j++)v[k-degree+j]-=v[k]*mod[j];return enc(v.slice(0,degree))};
  const sq=a=>M(a,a),cube=a=>M(a,sq(a)),assert=(b)=>{if(!b)throw Error("arithmetic mismatch")};
  for(let x=1;x<q;x++)assert(new Set(Array.from({length:q},(_,y)=>M(x,y))).size===q);
  const det=(a,b,c,x,y,z)=>{let u=S(A(a,b),x),v=S(A(a,c),y),w=S(A(b,c),z);return S(A(M(2,M(a,M(b,c))),M(2,M(u,M(v,w)))),A(M(2,M(a,sq(w))),A(M(2,M(b,sq(v))),M(2,M(c,sq(u))))))};
  let stars=0,zero=0,k4=0;
  for(let d=1;d<q;d++)for(let e=1;e<q;e++)for(let i=0;i<8;i++){
   let bits=[(i>>2)&1,(i>>1)&1,i&1],n=bits.reduce((s,b)=>s+b,0),[x,y,z]=bits.map(b=>b?d:e);
   let val=det(d,d,d,x,y,z),expect=[cube(e),M(d,sq(A(d,e))),M(d,sq(e)),cube(d)][n];
   assert(val===expect);assert((val===0)===(n===1&&A(d,e)===0));stars++;if(val===0)zero++;
  }
  for(let r=1;r<q;r++)for(let i=0;i<64;i++){
   let ds=Array.from({length:6},(_,j)=>i&(1<<j)?r:1);
   if(det(...ds)===0)assert(A(r,1)===0||A(sq(r),1)===0);k4++;
  }
  if(q===9){let P=[[0,0],[1,0],[2,4],[4,6],[6,6]];for(let i=0;i<5;i++)for(let j=0;j<i;j++){let x=S(P[i][0],P[j][0]),y=S(P[i][1],P[j][1]);assert([1,3].includes(S(sq(x),M(4,sq(y)))))}}
  if(q===3){let P=Array.from({length:9},(_,i)=>[i%3,Math.floor(i/3)]);for(let i=0;i<9;i++)for(let j=0;j<i;j++){let x=S(P[i][0],P[j][0]),y=S(P[i][1],P[j][1]);assert([1,2].includes(A(sq(x),sq(y))))}}
  rows.push({q,star_determinants:stars,zero_star_determinants:zero,four_vertex_gram_patterns:k4});
 }
 let edges=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);let tested=0;
 for(let mask=0;mask<1024;mask++){let valid=true;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){let s=0;for(let t=0;t<10;t++)if(edges[t].every(x=>[i,j,k].includes(x)))s+=(mask>>t)&1;if(s!==1)valid=false;}if(valid)throw Error("five-leaf witness");tested++;}
 return {scope:"exact finite arithmetic corroboration, not kernel grade",rows,five_leaf_patterns:tested,sharp_examples:{nonopposite_F9:5,opposite_F3:9},failures:0};
}
console.log(JSON.stringify(replay(),null,2));
