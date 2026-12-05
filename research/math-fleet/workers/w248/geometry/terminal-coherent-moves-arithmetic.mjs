function terminalIncidence(n, offsets=[0,1,2], details=false){
  const mod=x=>(x%n+n)%n;
  function eu(a,b){if(!b)return[a,1,0];const[g,x,y]=eu(b,a%b);return[g,y,x-Math.floor(a/b)*y];}
  const ranks=new Int32Array(n*n), cols=[];
  for(let a=0;a<n;a++)for(let c=0;c<n;c++){
    if(a*n+c>=mod(-a)*n+mod(-c))continue;
    let[k,x,y]=eu(a,c),[d,s]=eu(k,n);if(d!==1)continue;
    let u=mod(x*s),v=mod(y*s),rank=1+cols.length;
    ranks[a*n+c]=rank;ranks[mod(-a)*n+mod(-c)]=-rank;cols.push([a,c,u,v]);
  }
  const Q=cols.length*n,G=2*Q,rot=new Uint32Array(Q),inv=new Uint32Array(Q);
  function encode(a,b,c,d){const r=ranks[mod(a)*n+mod(c)],s=r<0?1:0,i=Math.abs(r)-1,[,,u,v]=cols[i];return 2*(i*n+mod((s?-1:1)*(u*b+v*d)))+s;}
  for(let r=0;r<cols.length;r++){let[a,c,u,v]=cols[r];for(let t=0;t<n;t++){
    let b=mod(t*a-v),d=mod(t*c+u),q=r*n+t;
    rot[q]=encode(b,-a,d,-c);inv[q]=encode(d,-b,-c,a);
  }}
  const id=encode(1,0,0,1),h=new Uint8Array(G),bfs=new Uint32Array(G);
  let tail=1,D=0;h[id]=1;bfs[0]=id;
  for(let i=0;i<tail;i++){const g=bfs[i],q=g>>1,s=g&1,t=q%n,nd=h[g]+1;
    const g1= t===n-1?g-2*(n-1):g+2,g2=t===0?g+2*(n-1):g-2,g3=rot[q]^s,g4=g3^1;
    for(const y of [g1,g2,g3,g4])if(!h[y]){h[y]=nd;D=Math.max(D,nd-1);bfs[tail++]=y;}}
  if(tail!==G)throw Error('unreachable');
const H=q=>Math.min(h[2*q],h[2*q+1])-1;
const neigh=q=>[q%n===n-1?q-n+1:q+1,q%n===0?q+n-1:q-1,rot[q]>>1];
const inverse=q=>inv[q]>>1,opp=[1,0,2];
let DQ=0;for(let q=0;q<Q;q++)DQ=Math.max(DQ,H(q));
const high=[],pos=new Map();let p=0;
for(let q=0;q<Q;q++){if(H(q)===DQ){pos.set(q,high.length);high.push(q)}else if(H(q)===DQ-1)p++;}
const N=new Set();for(const q of high)for(const y of neigh(q))if(H(y)===DQ-1)N.add(y);
const good=[],matched=[],arithmetic=[];
for(let a=0;a<3;a++){
 const adj=high.map(x=>{const y=inverse(neigh(inverse(x))[opp[a]]);return [...new Set([y,...neigh(y)].map(z=>pos.get(z)).filter(v=>v!==undefined))]});
 good.push(adj.filter(v=>v.length).length);
 const mat=new Int32Array(high.length).fill(-1);
 function enlarge(i,seen){for(const j of adj[i])if(!seen[j]){seen[j]=1;if(mat[j]<0||enlarge(mat[j],seen)){mat[j]=i;return true;}}return false;}
 let count=0;for(let i=0;i<high.length;i++)if(enlarge(i,new Uint8Array(high.length)))count++;matched.push(count);
}
const total=good.reduce((x,y)=>x+y,0),feasible=matched.reduce((x,y)=>x+y,0),f=high.length;
if(total<3*f-2*(p-N.size)||feasible>total||matched[0]!==matched[1])throw Error('boundary or matching identity');
const diagonal=high.map(q=>{const j=q%n,[a,c,u,v]=cols[(q-j)/n],b=mod(j*a-v),d=mod(j*c+u);
    const type=b===0&&c===0?(a===d?'I':a===mod(-d)?'D':null):null;return {mat:[a,b,c,d],type};});
return {n,D:DQ,f,p,diagonal:diagonal.filter(v=>v.type),rightExterior:N.size,accessible:good,matched,aboveFiveHalves:2*feasible>5*f};
}

const top=Number(process.argv[2]??101),rows=[];
for(let n=3;n<=top;n+=2)rows.push(terminalIncidence(n));
console.log(JSON.stringify({top,rows},null,2));
