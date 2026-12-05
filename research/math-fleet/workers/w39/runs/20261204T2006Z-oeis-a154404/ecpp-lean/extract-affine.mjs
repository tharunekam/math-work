import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function affineCheckpoints(rows){
  let result=[];
  const need=(b,m)=>{if(!b)throw Error(m)};
  function mod(a,n){a%=n;return a<0n?a+n:a}
  function inverse(a,n){let r=n,b=mod(a,n),x=0n,y=1n;while(b){let q=r/b;[r,b]=[b,r%b];[x,y]=[y,x-q*y]}need(r===1n,"nonunit");return mod(x,n)}
  for(const [i,row] of rows.entries()){
    const [n,t,s,originalA]=row.slice(0,4).map(BigInt), [x,y]=row[4].map(v=>mod(BigInt(v),n));
    const a=mod(originalA,n),b=mod(y*y-(x*x%n)*x-a*x,n),discriminant=mod(4n*(a*a%n)*a+27n*b*b,n);
    const discInv=inverse(discriminant,n),order=n+1n-t;
    need(order%s===0n&&mod(discriminant*discInv,n)===1n,"invalid order or discriminant");
    const q=order/s;
    function mul(k,X,Y){
      need(k>0n,"positive scalar");let v=X,w=Y,z=1n;
      for(const bit of k.toString(2).slice(1)){
        const vv=v*v%n,ww=w*w%n,zz=z*z%n,w4=ww*ww%n;
        const D=4n*v*ww%n,E=(3n*vv+a*(zz*zz%n))%n;
        const nv=mod(E*E-2n*D,n),nw=mod(E*(D-nv)-8n*w4,n);
        z=2n*w*z%n;v=nv;w=nw;
        if(bit==="1"){
          const z2=z*z%n,h=mod(X*z2-v,n),r=mod(Y*(z*z2%n)-w,n),h2=h*h%n,h3=h2*h%n,V=v*h2%n;
          const nx=mod(r*r-h3-2n*V,n),ny=mod(r*(V-nx)-w*h3,n);
          z=z*h%n;v=nx;w=ny;
        }
      }
      // Every intermediate Z is a factor of the next (doubling Z'=2YZ; mixed addition Z'=ZH).
      // A unit final Z certifies that all of the field formulas used were valid at every prime divisor.
      const inv=inverse(z,n),inv2=inv*inv%n;
      return [v*inv2%n,w*(inv2*inv%n)%n];
    }
    const [qx,qy]=mul(s,x,y);
    need(mod(qy*qy-(qx*qx%n)*qx-a*qx-b,n)===0n,"off-curve checkpoint");
    result.push({row:i+1,n:String(n),q:String(q),a:String(a),b:String(b),qx:String(qx),qy:String(qy),discInv:String(discInv)});
  }
  return result;
}
const raw=readFileSync(process.argv[2]);
const sha=createHash('sha256').update(raw).digest('hex');
if(sha!=='c320522248a5d9fe05f85e3a6d7e8bf29b736542acc89628d9fb1984ebd6125f')throw Error('wrong input');
const rows=JSON.parse(raw.toString('ascii').replace(/-?\d+/g,x=>'"'+x+'"'));
console.log(JSON.stringify({schema:'positive-6286-affine-ecpp-checkpoints/v1',
  raw_pari_git_blob:'a3dbdcd8b3aed3404d56b9d93d9ab098ea57cf8b',raw_pari_sha256:sha,
  coordinate_convention:'Q=[s]P, y^2=x^3+a*x+b over Z/nZ, 0<=a,b,qx,qy,discInv<n, discInv*(4*a^3+27*b^2)=1 modulo n',
  rows:affineCheckpoints(rows)},null,2));
