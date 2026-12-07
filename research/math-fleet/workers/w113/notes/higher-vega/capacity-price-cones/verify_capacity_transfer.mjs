const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function linear(P,Q){const n=Q-50n*P,d=20n*Q-200n*P,g=gcd(n,d);return [String(n/g),String(d/g)];}
function value(P,Q,k){const n=4n*k*(k-2n)*(5n*k*P+2n*Q)+5n*Q*(k+2n),d=20n*k*k*Q*(k+2n),g=gcd(n,d);return {under:50n*n<d,exact:[String(n/g),String(d/g)]};}
const cases=[[39n,2000n,641n,'1,644'],[182727088378752n,10000000200000001n,186n,'863645781062401,163454586324249620']];
for(const [p,q,k,expected] of cases){const a=value(p,q,k);if(!a.under||value(p,q,k-1n).under||linear(p,q).join()!==expected)throw Error('capacity transfer comparison');console.log(String(k),a.exact.join('/'));}
if(linear(199988283028043n,9999999800000000n).join()!=='11712971957,3200046787887828')throw Error('hull margin');
