function primitive(m){
 const q=2**m,M=q-1,E=new Int32Array(M),L=new Int32Array(q);
 for(let low=3;low<q;low+=2){
  let x=1,j=0;do{E[j]=x;L[x]=j;let y=2*x;x=y>=q?y^(q+low):y;j++}while(j<M&&x!==1);
  if(j===M&&x===1)return {q,M,E,L,low};
 }
 throw Error('no primitive modulus');
}
function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
function inv(a,m){let b=BigInt(m),t=0n,nt=1n,r=b,nr=BigInt(a)%b;while(nr){let q=r/nr;[t,nt]=[nt,t-q*nt];[r,nr]=[nr,r-q*nr]}if(r!==1n)throw Error('nonunit');return Number((t%b+b)%b)}
function named(m){
 const n=2*m,M=2**n-1,names=new Map();
 function add(name,d){let z=Number(BigInt(d)%BigInt(M));for(let i=0;i<n;i++){if(!names.has(z))names.set(z,name);z=(2*z)%M}}
 add('inverse',M-1);
 function pair(nm,d){d=Number(BigInt(d)%BigInt(M));add(nm,d);add('inverse '+nm,inv(d,M))}
 if(n%4===2)for(let i=1;i<n;i++)if(gcd(i,n)===2){let a=1n<<BigInt(i);pair('Gold '+i,a+1n);pair('Kasami '+i,a*a-a+1n)}
 if(n%8===4){const k=n/4,x=1n<<BigInt(k);pair('Bracken '+k,x*x+x+1n)}
 return names;
}
function tower(f){
 const {q,M,E,L}=f;function mul(x,y){return x&&y?E[(L[x]+L[y])%M]:0}
 function pow(x,d){return x?E[(L[x]*d)%M]:0}
 function tr(x){let t=x,a=x;for(let i=1;i<Math.log2(q);i++){a=mul(a,a);t^=a}if(t>1)throw Error('trace');return t}
 let eta=1;while(!tr(eta))eta*=2;
 function product(x,y){let a=x%q,b=Math.floor(x/q),c=y%q,d=Math.floor(y/q),v=mul(b,d);return (mul(a,c)^mul(eta,v))+q*(mul(a,d)^mul(b,c)^v)}
 function tp(x,d){let y=1;while(d){if(d%2)y=product(x,y);d=Math.floor(d/2);if(d)x=product(x,x)}return y}
 function xor(x,y){return (x%q^y%q)+q*(Math.floor(x/q)^Math.floor(y/q))}
 function diff(x,d){return xor(tp(x,d),tp(x+1-2*(x%2),d))}
 return {eta,pow,tp,diff};
}
function enumerate(m,upper){
 const f=primitive(m),{q,low}=f,{eta,pow,tp,diff}=tower(f),names=named(m),samples=[],missing=[],namedCases=[];let nonunits=0,prior=[];
 for(let h=1;h<=upper&&h<q;h+=2){
  const d=q-h;if(gcd(d,q*q-1)!==1){nonunits++;continue}
  if(names.has(d)){namedCases.push([m,h,d,names.get(d)]);continue}
  if(h===3&&m>=6){prior.push([m,h,'W23 q-3']);continue}
  let n=0,y=0,xs=[],method='base';const bins=new Map();
  function hit(v,x){const a=bins.get(v);if(!a){bins.set(v,[x]);return false}a.push(x);if(a.length<3)return false;y=v;xs=a.slice();return true}
  for(let x=0;x<q;x+=2)if(hit(pow(x,d)^pow(x+1,d),x))break;
  if(!xs.length){method='trace';for(let a=0;a<q;a+=2){const x=q+a;const v=Math.floor(tp(x,d)/q);if(hit(v,x))break}}
  if(!xs.length&&m<=13){
    method='full';for(let b=2;b<q&&!xs.length;b++)for(let a=0;a<q;a+=2){const x=q*b+a;if(++n>350000)break;if(hit(diff(x,d),x))break}
  }
  if(!xs.length){
    method='subfield';
    for(let k=2;k<m&&k<=6&&!xs.length;k++)if(m%k===0){
     const E=[0,...Array.from({length:2**k-1},(_,j)=>f.E[j*f.M/(2**k-1)])];
     const sub=new Map();
     for(const b of E){if(xs.length)break;for(const a of E){
      const x=a+q*b;if(x%2)continue;
      const v=diff(x,d),p=sub.get(v)||[];p.push(x);sub.set(v,p);
      if(p.length===3){y=v;xs=p;break}
     }}
    }
  }
  if(!xs.length){missing.push([m,h,d]);continue}
  if(new Set(xs.flatMap(x=>[x,x+1])).size!==6||!xs.every(x=>diff(x,d)===y&&diff(x+1,d)===y))throw Error('raw witness');
  samples.push([m,h,low,eta,y,...xs,method]);
 }
 return {m,nonunits,namedCases,prior,missing,samples};
}

const rows=[];for(let m=6;m<=19;m++)rows.push(enumerate(m,255));console.log(JSON.stringify(rows));
