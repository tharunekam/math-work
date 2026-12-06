function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function verify(maxR,steps){let orbits=0,rows=0,marked=0,regularExcluded=0;
 for(let r=1n;r<=BigInt(maxR);r+=2n){const M=r*r,b=4n*(M+1n),unit=2n*M+1n;for(const sign of [-1n,1n]){let A=1n,U=sign;orbits++;for(let n=0;n<=steps;n++){const old=A*A-1n,Ap=unit*A+r*U,Up=b*r*A+unit*U,y=Ap*Ap-1n,S=U+2n*r*A;A=Ap;U=Up;if(S*S%M!==1n%M||old<=0n)continue;rows++;
 const c=((M+1n)*S*S-1n)/M,cp=(S*S-1n)*(S*S+3n)/(4n*M),R=(S*S-4n*M-1n)/(4n*M);if(c<=b||cp<=c)throw Error("order");for(const x of [old,y])for(const d of [1n,b,c,cp])if(sqrt(1n+d*x)**2n!==1n+d*x)throw Error("neighbor");
 for(const x of [M,old,y]){const z=(1n+x)*(1n+c*x)*(1n+cp*x);if(sqrt(z)**2n!==z)throw Error("replacement");marked++;}
 const u=1n+M*cp;if(u!==(S*S+1n)**2n/4n||c<=M*(4n*M*M+11n*M+8n)||(cp-1n-c)%c===0n)throw Error("regular exclusion");regularExcluded++;
 }}}
 return {maxR,steps,orbits,rows,marked,regularExcluded};}

console.log(JSON.stringify(verify(51,84)));
