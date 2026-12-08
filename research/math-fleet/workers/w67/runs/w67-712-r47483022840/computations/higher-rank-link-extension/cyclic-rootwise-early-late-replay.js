function replay(){
 const assert=(b)=>{if(!b)throw Error("regression failure")};
 function* comps(n,k,p=[]){if(k===1){yield [...p,n];return}for(let i=0;i<=n;i++)yield* comps(n-i,k-1,[...p,i]);}
 const fac=n=>{let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f};
 function old(c,m){let q=c.length;for(let j=0;j<q;j++){let s=0,i=0;for(;i<m;i++){s+=c[(j+i)%q];if(s<i+2)break}if(i===m)return true}return false}
 function missing(c,m,J,L){let q=c.length;for(let j=0;j<q;j++){if(c[j]===m){if(J[j]&&c[(j+m)%q]===1)return true;for(let d=1;d<m;d++)if(J[j]&&(d<m-1||L[j])&&c[(j+d)%q]===1)return false}if(L[j]&&c[j]===m-1&&c[(j+m-1)%q]===2)return true}return old(c,m)}
 let counts={occupancies:0,obstruction_checks:0,word_patterns:0,periodic_profiles:0,tiled_profiles:0,period_four_profiles:0};
 for(let m=3;m<=6;m++)for(let q=m+1;q<=m+3;q++)for(const c of comps(q+1,q)){
   counts.occupancies++;
   let j=0;for(;j<q;j++){let s=0,i=0;for(;i<q;i++){s+=c[(j+i)%q];if(s<i+2)break}if(i===q)break}assert(j<q);
   let e=Array(q).fill(0),remain=m+1;for(let d=0;d<m;d++){let i=(j+d)%q;e[i]=Math.min(c[i],remain);remain-=e[i]}assert(remain===0&&old(e,m));
   for(let mask=0;mask<4;mask++){
     const J=Array.from({length:q},(_,i)=>mask===0||mask===1&&i%2===0||mask===2&&i===0||mask===3&&i%3!==1);
     const L=J.map((v,i)=>v&&(mask===0||mask===2||i%2===1));
     let f=e.slice();
     if(!missing(f,m,J,L)){
       assert(f[j]===m&&J[j]); let y=-1;
       for(let d=0;d<m;d++){let i=(j+d)%q;if(c[i]>e[i]){y=i;break}}
       if(y===j){f=Array(q).fill(0);f[j]=m+1}
       else if(y>=0){f[j]--;f[y]++}
       else{f=Array(q).fill(0);f[j]=m;f[(j+m)%q]=1}
     }
     assert(f.every((v,i)=>v<=c[i])&&f.reduce((a,b)=>a+b,0)===m+1&&missing(f,m,J,L));counts.obstruction_checks++;
   }
 }
 function word(m,x,J,L){const q=x.length;let P=0n;
 for(const c of comps(m+1,q)){if(missing(c,m,J,L)){let w=fac(m+1);for(const z of c)w/=fac(z); // sequential exact since product divides factorial
 for(let j=0;j<q;j++)w*=x[j]**BigInt(c[j]);P+=w;}counts.word_patterns++}return P}
 function window(m,x){let P=0n,q=x.length;for(const c of comps(m+1,m)){let s=0;if(!c.every((v,i)=>(s+=v)>=i+2))continue;let w=fac(m+1);for(const z of c)w/=fac(z);for(let j=0;j<q;j++){let a=w;for(let i=0;i<m;i++)a*=x[(j+i)%q]**BigInt(c[i]);P+=a;counts.word_patterns++}}return P}
 for(let m=3;m<=9;m++)for(let h=3;h<=m;h++)if(m%h===0){
  let q=2*m,den=BigInt(2*(m+1)),a=BigInt(Math.min(h*2*(m+1),m*m)),b=BigInt(h)*den-a;
  let x=Array.from({length:q},(_,j)=>j%h===0?a:j%h===1?b:0n);
  assert(window(m,x)===BigInt(q)*BigInt(m)**BigInt(m)*den**BigInt(m+1));
  let gain=0n;for(let j=0;j<q;j+=h){let s=0n;for(let d=1;d<=m-2;d++)s+=x[(j+d)%q];gain+=BigInt(m+1)*x[j]**BigInt(m)*(s-x[(j+m)%q]);}
  assert(gain===BigInt(q/h*(m+1))*a**BigInt(m)*(BigInt(m)*den-2n*a));counts.periodic_profiles++;
 }
 for(let q=5;q<=20;q++){
  let x=Array(q).fill(16n),J=Array(q).fill(false),L=J.slice(),t=Math.floor(q/5);
  for(let j=0;j<5*t;j+=5){J[j]=true;x[j+1]=17n;x[j+3]=15n}
  assert(word(3,x,J,L)===27n*BigInt(q)*16n**4n-14722n*BigInt(t));counts.tiled_profiles++;
 }
 for(const q of [4,8,12,16]){
  let x=Array.from({length:q},(_,i)=>[21n,20n,10n,13n][i%4]),J=x.map((_,i)=>i%4===0||i%4===3),L=x.map((_,i)=>i%4===0);
  assert(word(3,x,J,L)===1745897n*BigInt(q));counts.period_four_profiles++;
 }
 return counts;
}
console.log(JSON.stringify(replay()));
