function screenLarge(L,Q,seed=[],rounds=100){
 function fp(k,q){let a=0,b=1;for(const bit of k.toString(2)){let c=a*((2*b-a+q)%q)%q,d=(a*a+b*b)%q;[a,b]=bit==="0"?[c,d]:[d,(c+d)%q]}return [a,b]}
 const div=[];for(let k=2,u=L;k<=u;k++)if(u%k===0){div.push(k);do u/=k;while(u%k===0)}
 const sieve=new Uint8Array(Q+1),menus=[],out=[];let ord=[],sq=[];for(let i=0;i<L;i++){if(!(i%3))ord.push(i);else sq.push(i)}
 for(let q=2;q<=Q;q++)if(!sieve[q]){if(q*q<=Q)for(let j=q*q;j<=Q;j+=q)sieve[j]=1;if(q===2)continue;const [x,y]=fp(L,q);if(x||y!==1)continue;let P=L;
 for(const k of div)while(P%k===0){const [z,w]=fp(P/k,q);if(z||w!==1)break;P/=k}
 const roots=new Int32Array(q);for(let g=1;g<=(q-1)/2;g++)roots[g*g%q]=g;const F=new Uint32Array(P);let a=0,b=1;for(let i=0;i<P;i++){F[i]=a;[a,b]=[b,(a+b)%q]}
 menus.push({q,P,F,roots})}
 const totalMenus=menus.length;function take(menu,v){const {F,P,q,roots}=menu;let A=ord.length,B=sq.length;ord=ord.filter(s=>(F[s%P]-2+q)%q!==v);sq=sq.filter(t=>((F[t%P]**2-9)%q+q)%q!==v);out.push({q,period:P,m:roots[v],m2:v,ordinary_removed:A-ord.length,squared_removed:B-sq.length});menus.splice(menus.indexOf(menu),1)}
 if(!seed.length)seed=[[3,1],[5,4],[17,13]];for(const [q,v]of seed){const menu=menus.find(z=>z.q===q);if(!menu||!menu.roots[v])throw Error("bad fixed residue "+q);take(menu,v)}
 while(menus.length&&out.length<rounds){let best=null,amt=0;for(const menu of menus){const {q,P,F,roots}=menu,sc=new Int32Array(q);for(const i of ord)sc[(F[i%P]-2+q)%q]+=2;for(const i of sq)sc[((F[i%P]**2-9)%q+q)%q]++;
 for(let v=1;v<q;v++)if(roots[v]&&sc[v]>amt){amt=sc[v];best={menu,v}}}if(!best)break;take(best.menu,best.v)}
 let C=0n,M=1n,phi=1n;for(const {q,m}of out){let a=C,k=0;while(Number(a%BigInt(q))!==m){a+=M;if(++k>=q)throw Error("crt")}C=a;M*=BigInt(q);phi*=BigInt(q-1)}
 return {L,Q,primes_searched:totalMenus,selected:out,crt:String(C),modulus:String(M),totient:String(phi),ordinary_survivors:ord.length,squared_survivors:sq.length,ordinary_indices:ord,squared_indices:sq,exit:0}
}
const seed=[[3,1],[5,4],[17,13],[7,4],[11,3],[23,6],[41,32],[31,16],[61,57],[13,3],[29,28],[241,174],[211,183],[421,417],[281,245],[19,11],[107,4],[1009,148],[53,24],[109,61],[271,155],[911,828],[71,16],[83,7],[167,54],[541,124],[631,71]];
if(require.main===module)console.log(JSON.stringify(screenLarge(2162160,120000,seed)));
