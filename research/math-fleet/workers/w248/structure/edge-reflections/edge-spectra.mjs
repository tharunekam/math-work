import fs from 'node:fs';

function edgeShells(n){
  const mod=x=>(x%n+n)%n;
  function bez(a,b){if(b===0)return [a,1,0];const [g,u,v]=bez(b,a%b);return [g,v,u-Math.floor(a/b)*v];}
  let C=new Int32Array(n*n).fill(-1),aa=[],cc=[],uu=[],vv=[];
  for(let a=0;a<n;a++)for(let c=0;c<n;c++){let [g,u,v]=bez(a,c),[h,k]=bez(g,n);if(h!==1)continue;C[a*n+c]=aa.length;aa.push(a);cc.push(c);uu.push(mod(u*k));vv.push(mod(v*k));}
  function id(a,b,c,d){let i=C[a*n+c];if(i<0)throw Error('invalid column');return i*n+(uu[i]*b+vv[i]*d)%n;}
  const N=aa.length*n,dist=new Uint8Array(N).fill(255),queue=new Uint32Array(N);
  let k=id(1,0,0,1),head=0,tail=1;dist[k]=0;queue[0]=k;
  const P=[];P[0]=1;
  while(head<tail){let h=queue[head++],x=h%n,i=(h-x)/n,a=aa[i],c=cc[i],b=mod(-vv[i]+x*a),d=(uu[i]+x*c)%n;
    const s=id(b,mod(-a),d,mod(-c)),si=id(mod(-b),a,mod(-d),c),j=dist[h]+1;
    for(let y of [s,si,h-x+(x+1)%n,h-x+(x+n-1)%n])if(dist[y]===255){dist[y]=j;queue[tail++]=y;P[j]=(P[j]||0)+1;}}
  if(tail!==N)throw Error('disconnected');
  const A=[0,1].map(()=>({Q:Array(P.length).fill(0),H:Array(P.length).fill(0),K:Array(P.length).fill(0),M:[],B:[]}));
  for(let h=0;h<N;h++){let x=h%n,i=(h-x)/n,a=aa[i],c=cc[i],b=mod(-vv[i]+x*a),d=(uu[i]+x*c)%n,e=dist[h];
    let near=[id(c,d,mod(-a),mod(-b)),id(mod(a-c),mod(b-d),c,d)];
    let fix=[a===c&&b===mod(-d),c===0&&mod(2*b)===d];
    for(let j=0;j<2;j++){let f=dist[near[j]],r=A[j];if(e<f)r.Q[e]++;if(e===f)r.H[e]++;if(fix[j])r.K[e]++;}
  }
  for(let r of A){for(let i=0;i<P.length;i++){if(P[i]!==r.Q[i]+(r.Q[i-1]||0)+r.H[i])throw Error('fold identity');if(r.K[i]>r.H[i]||(r.H[i]-r.K[i])%2)throw Error('fixed identity');r.M[i]=2*r.Q[i]+r.H[i];r.B[i]=r.Q[i]+(r.H[i]+r.K[i])/2;}}
  return {n,P,A};
}

const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8').trim().split('\n');
const source=read('../../enumeration/signed-sphere-polynomials-2-1024.csv');
const raw=new Map(source.filter(x=>/^\d+,/.test(x)).map(x=>{const [n,...row]=x.split(',').map(Number);return [n,row];}));
for(const line of read('edge-spectra-odd.jsonl')){const expected=JSON.parse(line), actual=edgeShells(expected.n);if(JSON.stringify(actual)!==JSON.stringify(expected)||actual.P.join()!==raw.get(expected.n).join())throw Error('odd mismatch '+expected.n);}
for(const line of read('even-quotient-spheres.csv').slice(1)){let [n,...q]=line.split(',').map(Number),p=raw.get(n);if(q.length+1!==p.length||p.some((x,i)=>x!==(q[i]||0)+(q[i-1]||0)))throw Error('even mismatch '+n);let peak=q.indexOf(Math.max(...q));if(q.some((v,i)=>i>0&&(i<=peak?v<q[i-1]:v>q[i-1])))throw Error('valley '+n);}
console.log('Checked 160 odd edge spectra and 512 full even folds');
