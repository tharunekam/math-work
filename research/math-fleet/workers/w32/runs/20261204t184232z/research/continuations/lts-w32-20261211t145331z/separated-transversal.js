function separated(){
const mult=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},bc=x=>{let n=0;for(;x;x&=x-1)n++;return n},primes=(start,n)=>{let P=[];for(let p=start;P.length<n;p++){if(p%4!==1)continue;let i=2;while(i*i<=p&&p%i!==0)i++;if(i*i>p)P.push(p)}return P},factor=p=>{for(let a=1;a*a<p;a+=2){let b=Math.sqrt(p-a*a);if(Number.isInteger(b)&&b%2===0)return[BigInt(a),BigInt(b)]}throw Error("factor")};
function test(groups,L){
let g=groups.length,b=g*L,rows=groups.flatMap(e=>Array.from({length:L},()=>e)),small=primes(5,3*g),M=1n;for(let h=0;h<g;h++)M*=BigInt(Math.max(small[3*h+groups[h][0]-1],small[3*h+groups[h][1]-1]));
let big=primes(Number(M)+1,3*(b-g+1)),P=[],v=0;for(let i=0;i<=b;i++){if(i<b&&i%L===0)P.push(...small.slice(3*(i/L),3*(i/L+1)));else P.push(...big.slice(3*v,3*++v))}
let F=P.map(factor),Q=P.reduce((a,p)=>a*BigInt(p),1n),A=[],B=[],TA=[],TB=[],flip=0;for(let h=0;h<g;h++)flip|=1<<(h*L);
for(let t=0;t<(1<<b);t++){let even=true,odd=true;for(let h=0;h<g;h++){let k=bc((t>>(h*L))&((1<<L)-1))%2;even&&=k===0;odd&&=k===1}if(even)TA.push(t);if(odd)TB.push(t)}
function point(t,a){let z=[1n,0n];for(let k=0;k<P.length;k++){let i=Math.floor(k/3),j=k%3+1,[x,y]=F[k];if(i<b&&rows[i][(t>>i)&1]===j)z=mult(z,[BigInt(P[k]),0n]);else z=mult(z,[x,bc(a&j)%2?-y:y])}return z}
for(let t of TA)for(let a=0;a<4;a++)A.push(point(t,a));for(let t of TB)for(let a=0;a<4;a++)B.push(point(t,a));
const n=A.length,AX=A.map(z=>[(z[0]-1n)/2n,z[1]/2n]),BX=B.map(z=>[(-z[0]-1n)/2n,-z[1]/2n]);if(new Set([...AX,...BX].map(z=>z.join(","))).size!==2*n)throw Error("disjoint");
let K=new Set(),S=new Set(),G=0n;for(let z of A)for(let w of B){let d=norm([z[0]+w[0],z[1]+w[1]])/4n;K.add(d);S.add(gcd(d,Q));G=gcd(G,d)}
let T=new Set(),NA=AX.map(norm),NB=BX.map(norm);for(let i=0;i<n;i++)for(let j=0;j<n;j++){let d=NA[i]+NB[j]-2n*(AX[i][0]*BX[j][0]+AX[i][1]*BX[j][1]);if(!K.has(d))throw Error("replay");T.add(d)}if(T.size!==K.size)throw Error("replay count");
let W=new Set(),residualMax=0n,maxRadius=0n,checks=0;for(let t of TA){let u=t^flip,z=point(t,0),w=point(u,0),d=norm([z[0]+w[0],z[1]+w[1]])/4n;if(!K.has(d)||W.has(d)||d%Q!==0n)throw Error("injective");W.add(d);let D=d/Q,C=1n;for(let i=0;i<b;i++)if(i%L!==0){let [a,b]=rows[i],selected=rows[i][(t>>i)&1];for(let j of [a,b]){let p=BigInt(P[3*i+j-1]);if((D%p===0n)!==(j===selected))throw Error("decode");checks++}C*=BigInt(P[3*i+selected-1])}if(D%C!==0n)throw Error("factor");let R=D/C;if(R<1n||R>M)throw Error("residual bound");if(R>residualMax)residualMax=R}
for(let z of [...A,...B])if(norm(z)>maxRadius)maxRadius=norm(z);if(maxRadius>=Q**4n)throw Error("subperiod");
return {groups,L,n,K:K.size,supports:S.size,selectedAnchorLabels:W.size,allSelectedSameSupport:true,mismatchMax:M.toString(),actualResidualMax:residualMax.toString(),minCommonPrime:big[0],gcd:G.toString(),supportDecodeChecks:checks,completeEdges:n*n,replayEdges:n*n,primeList:P}
}
return [test([[1,2],[1,3]],3),test([[1,2],[1,3],[2,3]],3),test([[1,2],[1,3]],4)]
}
console.log(JSON.stringify(separated(),null,2));
