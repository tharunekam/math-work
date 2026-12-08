function verifyRoots(roots,z){function pow(a,e,m){let x=1n;for(const b of e.toString(2)){x=x*x%m;if(b==="1")x=x*a%m}return x}
 const M=BigInt(z.modulus),C=BigInt(z.crt),seen=new Set;for(const row of roots){const m=BigInt(row.m),k=BigInt(row.k),rad=1n<<BigInt(row.a),g=BigInt(row.base);if(m!==k*rad+1n||k<1n||k>=rad||k%2n!==1n||m%M!==C||g<=1n||g>=m||pow(g,(m-1n)/2n,m)!==m-1n||seen.has(row.m)||row.m.length>=225931)throw Error("failed Proth or domain certificate");seen.add(row.m)}return {certified_original_prime_roots:roots.length,min_digits:Math.min(...roots.map(r=>r.m.length)),max_digits:Math.max(...roots.map(r=>r.m.length)),exit:0}}

if(require.main===module)console.log(JSON.stringify(verifyRoots(require('./proth-roots.json'),require('./screen.json'))));
