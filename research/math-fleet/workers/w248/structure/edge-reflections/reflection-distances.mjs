import fs from 'node:fs';

function fareyReflectionDistances(n){
  const powers=[];let rem=n;
  for(let p=2;p*p<=rem;p++){if(rem%p)continue;let q=1;while(rem%p===0){q*=p;rem/=p;}powers.push([p,q]);}
  if(rem>1)powers.push([rem,rem]);
  const local=powers.map(([p,q])=>{
    let size=q+q/p,mod=x=>(x%q+q)%q;
    function inverse(v){let a=v,b=q,u=1,w=0;while(b){let k=Math.floor(a/b);[a,b]=[b,a-k*b];[u,w]=[w,u-k*w];}if(a!==1)throw Error('nonunit');return mod(u);}
    function encode(a,b){a=mod(a);b=mod(b);return b%p?mod(a*inverse(b)):q+mod(b*inverse(a))/p;}
    let S=new Uint32Array(size),T=new Uint32Array(size),I=new Uint32Array(size);
    for(let i=0;i<size;i++){const [a,b]=i<q?[i,1]:[1,p*(i-q)];S[i]=encode(-b,a);T[i]=encode(a+b,b);I[i]=encode(a-b,b);}
    return {size,encode,gens:[S,T,I]};
  });
  const N=local.reduce((v,x)=>v*x.size,1),action=[new Uint32Array(N),new Uint32Array(N),new Uint32Array(N)];
  for(let i=0;i<N;i++){let a=i,m=1;
    for(let f of local){let u=a%f.size;a=Math.floor(a/f.size);for(let j=0;j<3;j++)action[j][i]+=m*f.gens[j][u];m*=f.size;}}
  function line(a,b){let i=0,m=1;for(let f of local){i+=m*f.encode(a,b);m*=f.size;}return i;}
  const inf=line(1,0),zero=line(0,1),plus=line(1,1),minus=line(-1,1),half=line(1,2);
  const start=inf*N+zero;
  function distance(finish){
    if(finish===start)return 0;
    let front=[[start],[finish]],seen=[new Set(front[0]),new Set(front[1])];
    for(let d=1;d<=n*2;d++){let i=front[0].length<=front[1].length?0:1,next=[];
      for(let v of front[i]){let a=Math.floor(v/N),b=v%N;
        for(const g of action){let w=g[a]*N+g[b];if(seen[i].has(w))continue;if(seen[i^1].has(w))return d;seen[i].add(w);next.push(w);}}
      front[i]=next;
    }throw Error('unreachable target');
  }
  return [plus*N+minus,minus*N+plus,inf*N+half,half*N+inf].map(distance);
}

function palindromeMinimum(n,center,sign){
  const mod=x=>(x%n+n)%n,key=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
  function unpack(p){let d=p%n;p=Math.floor(p/n);let c=p%n;p=Math.floor(p/n);let b=p%n;return [Math.floor(p/n),b,c,d];}
  function move(p,j){let [a,b,c,d]=unpack(p);if(j===0)return key(b,mod(-a),d,mod(-c));if(j===1)return key(mod(-b),a,mod(-d),c);if(j===2)return key(a,(a+b)%n,c,(c+d)%n);return key(a,mod(b-a),c,mod(d-c));}
  function inv(x){let a=x,b=n,u=1,v=0;while(b){let k=Math.floor(a/b);[a,b]=[b,a-k*b];[u,v]=[v,u-k*v];}return a===1?mod(u):null;}
  const S=center==='S',start=key(1,0,0,1),ends=[];
  for(let a=1;a<n;a++){let b=inv(2*a);if(b===null)continue;let q=S?(sign===1?[a,mod(-b),a,b]:[a,b,mod(-a),b]):(sign===1?[a,b,0,mod(2*b)]:[a,mod(-b),mod(2*a),0]);ends.push(key(...q));}
  let visited=[new Map([[start,-1]]),new Map(ends.map(p=>[p,-1]))],front=[[start],ends];
  function path(p){let left=[],right=[],v=p;while(visited[0].get(v)!==-1){let j=visited[0].get(v);left.push(j);v=move(v,j^1);}v=p;while(visited[1].get(v)!==-1){let j=visited[1].get(v);right.push(j^1);v=move(v,j^1);}return [left.reverse().concat(right),v];}
  if(visited[1].has(start))throw Error('unexpected fixed identity');
  for(let d=1;d<5*n;d++){
    let i=front[0].length<=front[1].length?0:1,next=[];
    for(let p of front[i])for(let j=0;j<4;j++){let q=move(p,j);if(visited[i].has(q))continue;visited[i].set(q,j);next.push(q);if(visited[i^1].has(q)){
        let [w,t]=path(q);if(w.length!==d||w.reduce(move,start)!==t)throw Error('invalid witnessing path');
        let letter=S?1:3,pal=w.slice().reverse().concat([letter],w);let u=pal.reduce(move,start),unit=sign===1?1:n-1;
        if(u!==key(unit,0,0,unit))throw Error('invalid palindrome');
        return {d,w:w.join(''),x:unpack(t),fixed:ends.length};
    }}front[i]=next;
  }throw Error('unreached');
}

const expected=fs.readFileSync(new URL('reflection-distances.csv',import.meta.url),'utf8').trimEnd().split('\n').slice(1);
const witness=fs.readFileSync(new URL('signed-reflection-witnesses.jsonl',import.meta.url),'utf8').trimEnd().split('\n').map(JSON.parse);
for(let i=0;i<expected.length;i++){
  const [n,...data]=expected[i].split(',').map(Number);
  if(n!==2*i+3)throw Error('missing odd modulus');
  const d=fareyReflectionDistances(n);
  if(d.some((v,j)=>v!==data[j])||2*Math.min(d[0],d[2])+1!==data[4]||2*Math.min(...d)+1!==data[5])throw Error('distance discrepancy at '+n);
  if(i<witness.length){let original=[['S',1],['S',-1],['T',1],['T',-1]].map(([center,sign])=>palindromeMinimum(n,center,sign));
    if(original.some((v,j)=>v.d!==d[j])||JSON.stringify(original)!==JSON.stringify(witness[i].witnesses))throw Error('signed group discrepancy at '+n);}
}
console.log(expected.length+' odd levels and '+4*witness.length+' signed group shortest paths checked');
