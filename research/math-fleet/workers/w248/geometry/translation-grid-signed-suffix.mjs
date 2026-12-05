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
const hst=Array(D+1).fill(0),layers=Array.from({length:D+1},()=>[]);for(let x=0;x<G;x++){let v=h[x]-1;hst[v]++;if(v>=D-offsets)layers[v].push(x)}
const inverse=x=>inv[x>>1]^(x&1),rt=(x,e)=>{let q=x>>1,j=q%n;return e===1?(j===n-1?x-2*(n-1):x+2):(j===0?x+2*(n-1):x-2);};
const delta=[[1,0],[-1,0],[0,1],[0,-1]];
const grid=x=>[inverse(rt(inverse(x),-1)),inverse(rt(inverse(x),1)),rt(x,1),rt(x,-1)];
const base=a=>a===0?0:a+Math.ceil(2*Math.sqrt(a))+1;
let out=[];
for(let d=D;d>=Math.max(1,D-offsets);d--){const F=new Set(layers[d]),exterior=new Set(),remaining=new Set(F),parts=[];
  while(remaining.size){
    let x=remaining.values().next().value,positions=new Map([[x,[0,0]]]),todo=[x],seenHigh=new Set([x]),outer=new Set(),flat=true;remaining.delete(x);
    for(let i=0;i<todo.length;i++){
      const x=todo[i],par=positions.get(x),high=F.has(x);
      const adj=grid(x);for(let j=0;j<4;j++){const y=adj[j],yh=F.has(y);if(!high&&!yh)continue;
        const want=[par[0]+delta[j][0],par[1]+delta[j][1]];
        if(positions.has(y)){const there=positions.get(y);if(there[0]!==want[0]||there[1]!==want[1])flat=false;}
        else{positions.set(y,want);todo.push(y);if(yh){seenHigh.add(y);remaining.delete(y)}else{outer.add(y);exterior.add(y);}}
      }
    }
    const m=seenHigh.size;let a=0;for(const y of seenHigh){const [i,j]=positions.get(y);if((i+j)%2===0)a++}
    const b=m-a,lb=flat?Math.max(0,base(a)-b)+Math.max(0,base(b)-a):null;
    if(flat&&outer.size<lb)throw Error('grid isoperimetry');
    parts.push({m,flat,lb,outer:outer.size});
  }
  const coordinates = x => {const q=x>>1,j=q%n,[a,c,u,v]=cols[(q-j)/n],s=(x&1)?-1:1;return [mod(s*a),mod(s*(j*a-v)),mod(s*c),mod(s*(j*c+u))];};
  const activeC=new Set(Array.from(F,x=>coordinates(x)[2])),emptyRot=new Set();
  for(const x of F){const q=x>>1,s=x&1,g=rot[q]^s,xi=inverse(x),gleft=inverse(rot[xi>>1]^(xi&1));
    for(const y of [g,g^1,gleft,gleft^1])if(!activeC.has(coordinates(y)[2])){if(F.has(y)||exterior.has(y))throw Error("sheet overlap");emptyRot.add(y)}}
  const total=parts.reduce((s,v)=>s+(v.flat?v.lb:v.outer),0);
  if(parts.reduce((s,v)=>s+v.outer,0)!==exterior.size||exterior.size>hst[d-1]+(hst[d+1]??0))throw Error('disjoint or physical neighbor');
  out.push({d,n,f:hst[d],p:hst[d-1],above:hst[d+1]??0,exterior:exterior.size,structural:total,
    vacantRotation:emptyRot.size,augmented:total+emptyRot.size,activeLowerLeft:[...activeC].sort((a,b)=>a-b),components:parts.length,nonflat:parts.filter(v=>!v.flat).length,maxComponent:Math.max(...parts.map(v=>v.m))});
}
return out;}

function checkSmallParityBounds(){
  const expand=n=>n===0?0:n+Math.ceil(2*Math.sqrt(n))+1;
  for(let m=1;m<=12;m++)for(let a=0;a<=m;a++){
    const b=m-a,lo=Math.max(0,expand(a)-b)+Math.max(0,expand(b)-a);
    if(lo<m||(m<=4&&lo<2*m))throw Error('finite checkerboard bound');
  }
}
checkSmallParityBounds();
const smallest=Number(process.argv[2]??5),largest=Number(process.argv[3]??199),offsets=Number(process.argv[4]??3),rows=[];
for(let n=smallest;n<=largest;n+=2)for(const v of terminalIncidence(n,offsets)){
  const row={n:v.n,d:v.d,f:v.f,p:v.p,above:v.above,exterior:v.exterior,structural:v.structural,
    components:v.components,nonflat:v.nonflat,maxComponent:v.maxComponent};
  if(n>=5&&v.above===0&&v.structural<v.f){row.activeLowerLeft=v.activeLowerLeft;row.vacantRotation=v.vacantRotation;row.augmented=v.augmented;}
  rows.push(row);
}
console.log(JSON.stringify({smallest,largest,offsets,rows},null,2));
