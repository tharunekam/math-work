export function projectiveMasks(p) {
  const mod=x=>(x%p+p)%p,inverse=Array(p).fill(0),ch=Array(p).fill(-1);ch[0]=0;
  for(let i=1;i<p;i++){ch[i*i%p]=1;let a=i,b=p,c=1,d=0;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[c,d]=[d,c-q*d];}if(a!==1)throw Error("p must be prime");inverse[i]=mod(c);}
  function det(a,b) {return a===p?(b===p?0:1):b===p?p-1:mod(a-b);}
  function triple(a,b,c){return ch[mod(det(a,b)*det(b,c)*det(c,a))];}
  function ratio(x,a,b,c){const den=mod(det(x,c)*det(b,a));return den?mod(det(x,a)*det(b,c)*inverse[den]):p;}
  function projectiveContains(A,P){
    if(A.length<P.length)return false;
    const image=P.slice(3).map(x=>ratio(x,P[0],P[1],P[2]));
    for(const a of A)for(const b of A)if(b!==a)for(const c of A)if(c!==a&&c!==b){
      const values=new Set(A.map(x=>ratio(x,a,b,c)));if(image.every(r=>values.has(r)))return true;
    }return false;
  }
  const patterns=[[0,1,3,4],[0,1,3,5,6],[0,1,3,5,7,8]],sigma=-ch[2];
  function valid(A){
    if(A.length<=2)return true;if(p%4!==1)return false;
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++)
      if(triple(A[i],A[j],A[k])!==sigma)return false;
    for(const P of patterns){
      if(P.some((a,i)=>P.some((b,j)=>j>i&&P.some((c,k)=>k>j&&triple(a,b,c)!==sigma))))continue;
      if(projectiveContains(A,P))return false;
    }return true;
  }
  function construct(){
    const A=[p];for(let x=0;x<p;x++)if(valid([...A,x]))A.push(x);return A;
  }
  function audit(A){
    let group=0,fail=0;
    for(let c=0;c<p;c++)for(let d=0;d<p;d++){
      if(c===0&&d===0)continue;if(c*p+d>mod(-c)*p+mod(-d))continue;
      const a0=c?0:inverse[d],b0=c?mod(-inverse[c]):0;
      for(let t=0;t<p;t++){
        group++;const a=mod(a0+t*c),b=mod(b0+t*d),occupied=[];
        for(const y of A){const xnum=y===p?d:mod(d*y-b),xden=y===p?mod(-c):mod(a-c*y);
          if(xden)occupied.push(mod(xnum*inverse[xden]));}
        const E=new Set(occupied),match=new Map;
        function augment(x,seen){for(const y of [mod(x+1),mod(x-1)])if(!E.has(y)&&!seen.has(y)){
          seen.add(y);if(!match.has(y)||augment(match.get(y),seen)){match.set(y,x);return true;}
        }return false;}
        if(occupied.some(x=>!augment(x,new Set)))fail++;
      }
    }return {group,fail};
  }
  return {valid,construct,audit,triple,character:x=>ch[mod(x)]};
}