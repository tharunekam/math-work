// node regular_leave_regularity_audit.js
function audit(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const counts={labeled_C4_free:0,labeled_irregular:0,regular_leave:0,irregular_regular_leave:0,irregular_regular_leave_delta_ge2:0,centered_general:0,constant_leave_budget:0,affine_controls:0};
 function check(adj,tag){
   const N=adj.length;if(!N)return null;const g=adj.map(r=>r.length),delta=Math.min(...g),D=Math.max(...g);
   let seen=new Set,ell=Array(N).fill(N-1);
   for(const row of adj)for(let a=0;a<row.length;a++)for(let b=a+1;b<row.length;b++){let x=Math.min(row[a],row[b]),y=Math.max(row[a],row[b]),id=x*N+y;if(seen.has(id))return null;seen.add(id);ell[x]--;ell[y]--}
   for(let i=0;i<N;i++)assert(adj[i].reduce((z,j)=>z+g[j]-1,0)===N-1-ell[i],"actual row identity");
   const T=g.reduce((a,b)=>a+b,0),R=ell.reduce((a,b)=>a+b,0),rmax=Math.max(...ell);
   const u=g.map(d=>BigInt(N*d-T));
   const v=ell.map((r,i)=>BigInt(N)*BigInt(N*r-R)+BigInt(T-N)*u[i]);
   const u2=u.reduce((s,x)=>s+x*x,0n),v2=v.reduce((s,x)=>s+x*x,0n);
   assert(v2<=BigInt(N)**2n*BigInt(D-1+rmax)*u2,"centered general inequality");
   counts.centered_general++;
   const regL=ell.every(x=>x===ell[0]),irreg=D!==delta;
   if(tag==="labeled"){counts.labeled_C4_free++;if(irreg)counts.labeled_irregular++}
   if(regL){counts.regular_leave++;if(irreg){counts.irregular_regular_leave++;assert(BigInt(T-N)**2n<=BigInt(N)**2n*BigInt(D-1+ell[0]),"mean budget");
     if(delta>=2){counts.irregular_regular_leave_delta_ge2++;assert(N-1>2*(delta-1)**2,"strict order");counts.constant_leave_budget++}
   }}
   return {N,delta,D,regular_leave:regL,leave_degree:regL?ell[0]:null,irregular:irreg,total_degree:T,order_bound_slack:N-1-2*(delta-1)**2};
 }
 for(let n=1;n<=6;n++){const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
   for(let mask=0;mask<2**edges.length;mask++){const adj=Array.from({length:n},()=>[]);for(let a=0;a<edges.length;a++)if(mask&(1<<a)){const [i,j]=edges[a];adj[i].push(j);adj[j].push(i)}check(adj,"labeled")}
 }
 const positives=[];
 for(const [q,poly] of [[2,3],[4,7],[8,11],[16,19],[32,37]]){
   function mul(a,b){let z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&q)a^=poly}return z}
   for(let a=1;a<q;a++){const s=new Set(Array.from({length:q},(_,b)=>mul(a,b)));assert(s.size===q,"field multiplication")}
   const n=2*q*q,adj=Array.from({length:n},()=>[]),add=(a,b)=>{adj[a].push(b);adj[b].push(a)};
   for(let x=0;x<q;x++)for(let y=0;y<q;y++)for(let m=0;m<q;m++){let b=y^mul(m,x);add(x*q+y,q*q+m*q+b)}
   for(let i=q*q;i<n;i+=2)add(i,i+1);
   const v=check(adj,"affine");assert(v&&v.delta===q&&v.D===q+1&&v.regular_leave&&v.leave_degree===q*q-1,"sharp affine control");
   positives.push({q,...v});counts.affine_controls++;
 }
 // Two-degree subdivision+matching control.
 const adj=Array.from({length:15},()=>[]);let l=5;const add=(a,b)=>{adj[a].push(b);adj[b].push(a)};
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){add(i,l);add(j,l);l++}for(let i=5;i<15;i+=2)add(i,i+1);
 const subdivision=check(adj,"subdivision");assert(subdivision&&subdivision.regular_leave&&subdivision.delta===3&&subdivision.D===4,"subdivision");
 const X=1000000,sieve=new Uint8Array(X+1);sieve.fill(1);sieve[0]=sieve[1]=0;for(let p=2;p*p<=X;p++)if(sieve[p])for(let j=p*p;j<=X;j+=p)sieve[j]=0;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},screen=[];
 for(const c of [0,1,2,3,5,10,20]){
  let eligible=0,excluded=0,irregular_not_excluded=0,regular_arithmetic_survivors=0,degree_checks=0;
  for(let p=3;p<=X;p+=2)if(sieve[p]){
    let k=2*Math.floor((Math.floor(Math.sqrt(p))-c-1)/2);if(k<4)continue;eligible++;
    assert((k+c+1)**2<=p&&p<(k+c+3)**2,"band");
    let irr=p-1>2*(k-1)**2;if(irr)irregular_not_excluded++;
    let reg=false;for(let d=k;d*(d-1)<=p-1;d+=2){degree_checks++;let h=gcd(p-1,d*(d-1));if(p<=(h-2)*(2*d+1)){reg=true;assert(3*h>d,"large divisor weaker p lower")}}
    if(reg)regular_arithmetic_survivors++;if(!reg&&!irr)excluded++;
  }
  screen.push({offset:c,eligible_prime_orders:eligible,excluded_all_circulant_leave:excluded,unexcluded_by_this_screen:eligible-excluded,regular_arithmetic_survivors,irregular_not_excluded,degree_checks});
 }
 return {scope:"Exact small labeled graph enumeration and actual affine incidence plus matching graphs; full-degree prime screen necessary only. Does not exclude noncirculant leaves or establish graph existence at surviving orders.",counts,affine_controls:positives,subdivision_control:subdivision,full_degree_prime_screen:screen};
}
const r=audit();if(JSON.stringify(r)!==JSON.stringify(audit()))throw Error('not deterministic');r.repeat_byte_identical=true;console.log(JSON.stringify(r,null,2));
