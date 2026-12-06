function verify(maxR){let checked=0;for(let r=1n;r<=BigInt(maxR);r++){const h=r*r,H=h+1n;
 if((4n*h+2n)**2n-4n!==16n*h*H)throw Error("shared discriminant");
 if((4n*h*h+6n*h)**2n+4n*h*(3n*h+4n)!==16n*h*H**3n)throw Error("constant resultant");
 if((4n*h+7n)**2n-12n*(5n*h+4n)!==16n*h*h-4n*h+1n)throw Error("last discriminant");
 if(16n*h*h-4n*h+1n<=0n||h*(3n*h+4n)*(-H)+h*H*(3n*h+4n)!==0n)throw Error("slope");checked++;}return {checked};}
console.log(JSON.stringify(verify(10000)));
