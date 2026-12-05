function nineZeta(){
 const seq=Array.from({length:16},()=>[]),labels=[];for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(let l=0;l<4;l++)labels.push([u,v,l]);
 for(let k=1;k<=6;k++){const m=2*k,q=2**m,M=q-1;let low,log,exp;for(low=1;low<q;low+=2){exp=new Uint32Array(2*M);log=new Uint32Array(q);let n=0,x=1;do{log[x]=n;exp[n]=exp[n+M]=x;n++;x*=2;if(x&q)x^=q+low}while(x!==1&&n<=M);if(n===M)break}
 const mul=(a,b)=>a&&b?exp[log[a]+log[b]]:0,trace=new Uint8Array(q);for(let x=0;x<q;x++){let t=0,y=x;for(let i=0;i<m;i++){t^=y;y=mul(y,y)}if(t>1)throw Error('trace');trace[x]=t}let w=exp[M/3],ls=[0,1,w,w^1],sums=Array(16).fill(0);
 for(let s=1;s<q;s++){let inv=exp[M-log[s]],s2=mul(s,s),s3=mul(s2,s),s5=mul(s2,s3);labels.forEach(([u,v,l],index)=>{let t=(u?(s3^inv):0)^(v?(s^inv):0)^mul(ls[l],s5^s^inv);sums[index]+=trace[t]?-1:1})}
 sums.forEach((s,i)=>seq[i].push(s))}
 return labels.slice(1).map(([u,v,l],index)=>{let degree=l?5:u?3:1,hasPole=(u^v^l)!==0,rank=degree-1+(hasPole?2:0),delta=hasPole?0:1,powers=seq[index+1].map(n=>-n-delta),c=[1];
 for(let k=1;k<=rank;k++){let n=0;for(let j=1;j<=k;j++)n+=c[k-j]*powers[j-1];if(n%k)throw Error('Newton');c.push(-n/k)}
 if(c[rank]!==4**(rank/2))throw Error('functional equation');for(let k=rank+1;k<=6;k++){let n=0;for(let j=1;j<=rank;j++)n+=c[j]*powers[k-1-j];if(n+powers[k-1])throw Error('recurrence')}return {u,v,lambda:l,sign:((v^(l>=2?1:0))?-1:1),missing_zero:delta,genus:rank/2,L:c}})}
function nineCount(rows,e){let q=4n**BigInt(e),sum=q-1n;for(let r of rows){const c=r.L.map(BigInt),p=[0n];for(let k=1;k<=e;k++){let t=k<c.length?BigInt(k)*c[k]:0n;for(let j=1;j<Math.min(k,c.length);j++)t+=c[j]*p[k-j];p.push(-t)}sum-=BigInt(r.sign)*(p[e]+BigInt(r.missing_zero))}if(sum%16n)throw Error('nonintegral');return sum/16n}

if(require.main===module){const rows=nineZeta();console.log(JSON.stringify({polynomials:rows,counts:[3,5,7,9,11,13,17,19,23,29,31,41,61].map(e=>[2*e,String(nineCount(rows,e))])},null,2))}
