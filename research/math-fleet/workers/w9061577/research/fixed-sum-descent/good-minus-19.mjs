// Arithmetic portion independent of PARI, using only integer operations.
const j = -19n;
const a = -36n*j*j;
const b = 216n*j**3n*(210768n-2n*j**3n+2n*j);
const [nx, dx, ny, dy] = [2984731647883206n, 361555677025n, 104251033206856664329896n, 217401620816747375n];
if (ny**2n*dx**3n !== dy**2n*(nx**3n+a*nx*dx**2n+b*dx**3n)) throw Error('point misses curve');
if (nx%5n===0n || dx%5n!==0n) throw Error('point reduction at 5');
function finite(p) {
  const q=BigInt(p), rem=x=>Number((x%q+q)%q);
  function inverse(n) { for(let i=1;i<p;i++) if(i*n%p===1) return i; return null; }
  const aa=rem(a),bb=rem(b),points=[];
  for(let x=0n;x<q;x++) for(let y=0n;y<q;y++) if(rem(y*y-x**3n-a*x-b)===0) points.push([Number(x),Number(y)]);
  function plus(P,Q) {
    if(!P)return Q; if(!Q)return P;
    const [x,y]=P,[u,v]=Q;
    if(x===u && (y+v)%p===0) return null;
    const m=x===u?(3*x*x+aa)*inverse(2*y%p)%p:((v-y+p)%p)*inverse((u-x+p)%p)%p;
    const xx=(m*m-x-u+2*p)%p;
    return [xx,(m*(x-xx)+p*p-y)%p];
  }
  const P=[[nx,dx],[ny,dy]].map(([n,d])=>{const h=inverse(rem(d)); return h===null?null:rem(n)*h%p;});
  return {p,a:aa,b:bb,disc:rem(-16n*(4n*a**3n+27n*b*b)),points,P,P3:P[0]===null?null:plus(plus(P,P),P)};
}
const rows=[5,7,11].map(finite);
if(rows.some(r=>r.disc===0) || String(rows.map(r=>r.points.length+1))!=='3,8,9' || String(rows[2].P3)!=='1,2') throw Error('finite certificate');
console.log(JSON.stringify(rows,null,2));
