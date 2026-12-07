/* Exact sparse polynomial comparison for planar mixed-Gram certificates.
   The polynomial variables are squared distance labels. A monomial uses
   four bits per exponent; the checked maximum total degree is fifteen.
   All coefficient operations use arbitrary-precision signed GMP integers. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using Z = mpz_class;
using Monomial = std::uint32_t;
using Polynomial = std::unordered_map<Monomial,Z>;
struct InputError : std::runtime_error { using std::runtime_error::runtime_error; };

Z integer(PyObject* x) {
    if (!x || !PyLong_CheckExact(x)) throw InputError("an integer field is missing");
    int overflow=0;
    long small=PyLong_AsLongAndOverflow(x,&overflow);
    if (!overflow) return Z(small);
    PyObject* rendered=PyObject_Str(x);
    if (!rendered) throw InputError("invalid coefficient");
    const char* decimal=PyUnicode_AsUTF8(rendered);
    if (!decimal) { Py_DECREF(rendered); throw InputError("invalid coefficient"); }
    Z value(decimal);
    Py_DECREF(rendered);
    return value;
}
Py_ssize_t size(PyObject* xs) {
    if (!xs || !PyList_CheckExact(xs)) throw InputError("expected a JSON array");
    return PyList_GET_SIZE(xs);
}
PyObject* at(PyObject* xs, Py_ssize_t i) {
    if (i<0 || i>=size(xs)) throw InputError("array index out of bounds");
    return PyList_GET_ITEM(xs,i);
}
PyObject* field(PyObject* row, const char* name) {
    if (!row || !PyDict_Check(row)) throw InputError("expected a JSON object");
    auto* entry = PyDict_GetItemString(row,name);
    if (!entry) throw InputError("expected field missing");
    return entry;
}
unsigned bounded(PyObject* x, unsigned limit) {
    if (!x || !PyLong_CheckExact(x)) throw InputError("missing index or exponent");
    long value=PyLong_AsLong(x);
    if (PyErr_Occurred() || value<0 || static_cast<unsigned long>(value)>=limit)
        throw InputError("index or exponent out of bounds");
    return static_cast<unsigned>(value);
}
void add_term(Polynomial& poly, Monomial w,const Z& delta) {
    if (delta!=0) poly[w]+=delta;
}
Monomial var(unsigned i) { return Monomial(1) << (4*i); }
struct LinearTerm { Monomial word; int coefficient; };
using Linear = std::array<LinearTerm,3>;

unsigned verify(PyObject* row,unsigned n,unsigned k) {
    if (n<4 || n>12 || k<1 || k>8 || integer(field(row,"n"))!=n)
        throw InputError("inconsistent arity");
    auto* pat = field(row,"pattern");
    if (size(pat) != n*(n-1)/2) throw InputError("bad upper triangle size");
    std::array<std::array<int,12>,12> table{};
    for (auto& v:table) v.fill(-1);
    unsigned counter=0, mask=0;
    for (unsigned i=0;i<n;i++) for (unsigned j=i+1;j<n;j++) {
        unsigned c=bounded(at(pat,counter++),k);
        mask |= 1u<<c; table[i][j]=table[j][i]=c;
    }
    if (mask!=(1u<<k)-1) throw InputError("palette is not exactly the requested set");
    Polynomial residual;
    auto scale=integer(field(row,"scale"));
    if (scale==0) throw InputError("zero scale");
    residual[0]=scale;
    auto* product = field(row,"product");
    unsigned degree=0;
    for (Py_ssize_t j=0;j<size(product);j++) {
        auto* factor=at(product,j);
        if (size(factor)!=2) throw InputError("a product factor needs labels and multiplicity");
        auto* labels=at(factor,0); auto len=size(labels);
        if (len<1 || len>2) throw InputError("bad factor arity");
        unsigned a=bounded(at(labels,0),k), b=len==2?bounded(at(labels,1),k):a;
        if (len==2 && a==b) throw InputError("zero difference factor");
        unsigned e=bounded(at(factor,1),16);
        if (!e || e+degree>15) throw InputError("unsupported total degree");
        degree+=e;
        while (e--) {
            Polynomial next;
            for (const auto& [w,z]:residual) {
                add_term(next,w+var(a),z);
                if (len==2) add_term(next,w+var(b),-z);
            }
            residual.swap(next);
        }
    }
    // One possible extra index value (-1) denotes a diagonal squared distance.
    auto dis=[](int d,int coeff) -> LinearTerm {
        return d<0 ? LinearTerm{0,0} : LinearTerm{var(d),coeff};
    };
    auto* terms=field(row,"terms");
    constexpr unsigned permutations[6][3]={{0,1,2},{1,2,0},{2,0,1},{0,2,1},{2,1,0},{1,0,2}};
    for (Py_ssize_t ti=0;ti<size(terms);ti++) {
        auto* t=at(terms,ti);
        if (size(t)!=4) throw InputError("bad minor record");
        unsigned base=bounded(at(t,0),n);
        std::array<std::array<unsigned,3>,2> side;
        for (int a=0;a<2;a++) {
            unsigned seen=1u<<base;
            auto* indices=at(t,1+a);
            if (size(indices)!=3) throw InputError("minor is not three by three");
            for (int j=0;j<3;j++) {
                unsigned v=bounded(at(indices,j),n);
                if (seen&(1u<<v)) throw InputError("repeated index inside a minor");
                seen |= 1u<<v; side[a][j]=v;
            }
        }
        std::array<std::array<Linear,3>,3> entries;
        for (int a=0;a<3;a++) for (int b=0;b<3;b++) {
            unsigned i=side[0][a],j=side[1][b];
            entries[a][b]={dis(table[base][i],1),dis(table[base][j],1),dis(table[i][j],-1)};
        }
        // Six cofactors, each with 27 unit signed contributions, bound every
        // unweighted coefficient by 162. Large input multipliers use GMP.
        std::unordered_map<Monomial,int> determinant;
        for (unsigned p=0;p<6;p++) {
            const auto& perm=permutations[p];
            for (auto a:entries[0][perm[0]]) for (auto b:entries[1][perm[1]])
                for (auto c:entries[2][perm[2]])
                    if (a.coefficient && b.coefficient && c.coefficient)
                        determinant[a.word+b.word+c.word]+=(p<3 ? 1 : -1)*a.coefficient*b.coefficient*c.coefficient;
        }
        auto* multiplier=at(t,3);
        for (Py_ssize_t mi=0;mi<size(multiplier);mi++) {
            auto* term=at(multiplier,mi);
            if (size(term)!=2) throw InputError("bad multiplier term");
            auto coeff=integer(at(term,0));
            auto* powers=at(term,1);
            if (size(powers)!=k) throw InputError("bad multiplier width");
            unsigned d=0; Monomial word=0;
            for (unsigned j=0;j<k;j++) {
                unsigned e=bounded(at(powers,j),16); d+=e; word+=e*var(j);
            }
            if (d+3!=degree) throw InputError("mixed product degree");
            for (const auto& [w,z]:determinant) if (z) add_term(residual,word+w,-coeff*z);
        }
    }
    for (const auto& [w,z]:residual) if (z!=0) throw InputError("nonzero symbolic residual");
    return degree;
}

PyObject* check(PyObject*,PyObject* args) {
    PyObject* row;
    unsigned n,k;
    if (!PyArg_ParseTuple(args,"OII",&row,&n,&k)) return nullptr;
    try { return PyLong_FromUnsignedLong(verify(row,n,k)); }
    catch(const std::exception& error) {
        if (!PyErr_Occurred()) PyErr_SetString(PyExc_ValueError,error.what());
        return nullptr;
    }
}
PyMethodDef methods[]={{"check",check,METH_VARARGS,"Verify the exact polynomial identity."},{nullptr,nullptr,0,nullptr}};
PyModuleDef module={PyModuleDef_HEAD_INIT,"_gramcoeff",nullptr,-1,methods};
}
PyMODINIT_FUNC PyInit__gramcoeff() {return PyModule_Create(&module);}
