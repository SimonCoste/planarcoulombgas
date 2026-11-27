// Triangular-periodic log Green function, up to an additive constant.
// Row summation of -log|2 sin(pi z)|, with the uniform-background quadratic.
#include <cmath>
#include <random>
#include <vector>
#include <algorithm>
static const double pi = std::acos(-1.), b = std::sqrt(3.)/2;
struct Pair { double v=0, x=0, y=0, xx=0, xy=0; };
static Pair green(double dx, double dy, double period, int order) {
    double x=dx/period, y=dy/period, row=std::nearbyint(y/b);
    y-=row*b; x-=row/2; x-=std::nearbyint(x);
    double s=std::sin(2*pi*x), c=std::cos(2*pi*x);
    double t=2*pi*y, ch=std::cosh(t), sh=std::sinh(t);
    // Half-angle form keeps the central denominator accurate near a particle.
    double den=2*(std::pow(std::sinh(t/2),2)+std::pow(std::sin(pi*x),2));
    Pair p;
    p.v=pi*y*y/b-0.5*std::log(2*den);
    if(order) {
        p.x=-pi*s/den; p.y=2*pi*y/b-pi*sh/den;
        p.xx=-2*pi*pi*(c*ch-1)/(den*den);
        p.xy=2*pi*pi*s*sh/(den*den);
    }
    static const double decay=std::exp(-2*pi*b);
    double left=std::exp(t), right=1/left;
    for(int j=1;j<=7;j++) {
        s=-s; c=-c; left*=decay; right*=decay;
        for(int sign : {-1,1}) {
            double a=sign==1?left:right;
            double small=a*(a-2*c), d=1+small;
            p.v-=0.5*std::log1p(small);
            if(order) {
                p.x-=2*pi*a*s/d;
                p.y+=sign*2*pi*a*(c-a)/d;
                p.xx-=4*pi*pi*a*(c*(1+a*a)-2*a)/(d*d);
                p.xy-=sign*4*pi*pi*a*s*(1-a*a)/(d*d);
            }
        }
    }
    p.x/=period; p.y/=period; p.xx/=period*period; p.xy/=period*period;
    return p;
}
extern "C" double total(int n,const double* x,double L,double* grad) {
    long double energy=0;
    std::fill(grad,grad+2*n,0.);
    for(int i=0;i<n;i++) for(int j=0;j<i;j++) {
        Pair p=green(x[2*i]-x[2*j],x[2*i+1]-x[2*j+1],L,1);
        energy+=p.v; grad[2*i]+=p.x; grad[2*i+1]+=p.y;
        grad[2*j]-=p.x; grad[2*j+1]-=p.y;
    }
    return energy;
}
extern "C" void curvature(int n,const double* x,double L,double* h) {
    for(int i=0;i<n;i++) {
        Pair p=green(x[2*i],x[2*i+1],L,1);
        h[3*i]=p.xx; h[3*i+1]=p.xy; h[3*i+2]=2*pi/(b*L*L)-p.xx;
    }
}

// Uniform periodic lookup in lattice coordinates for Metropolis differences.
// Recompute the singular region analytically; the marked-pin work is always exact.
static std::vector<double> table;
static int bins;
extern "C" void setup(int m) {
    bins=m; table.resize(m*m);
    for(int j=0;j<m;j++) for(int i=0;i<m;i++)
        table[j*m+i]=(i||j)?green((i+.5*j)/m,b*j/m,1,0).v:0.;
}
static double value(double dx,double dy,double L) {
    double v=dy/(b*L),u=dx/L-.5*v;
    u-=std::floor(u); v-=std::floor(v);
    if(std::min(u,1-u)<0.035 && std::min(v,1-v)<0.035) return green(dx,dy,L,0).v;
    u*=bins; v*=bins;
    int i=int(u)%bins,j=int(v)%bins,k=(i+1)%bins,h=(j+1)%bins;
    double s=u-std::floor(u),t=v-std::floor(v);
    return (1-t)*((1-s)*table[j*bins+i]+s*table[j*bins+k])
              +t*((1-s)*table[h*bins+i]+s*table[h*bins+k]);
}
extern "C" int sample(int n,double *x,const int *free_ids,int nf,double L,
                      double beta,int sweeps,unsigned seed,double step) {
    std::mt19937 gen(seed);
    std::uniform_real_distribution<double> uniform(0,1);
    std::vector<int> ids(free_ids,free_ids+nf);
    int accept=0;
    for(int sweep=0;sweep<sweeps;sweep++) {
        std::shuffle(ids.begin(),ids.end(),gen);
        for(int i:ids) {
            double sx=step*(2*uniform(gen)-1),sy=step*(2*uniform(gen)-1),de=0;
            for(int j=0;j<n;j++) if(j!=i) {
                double dx=x[2*i]-x[2*j], dy=x[2*i+1]-x[2*j+1];
                de+=value(dx+sx,dy+sy,L)-value(dx,dy,L);
            }
            if(de<=0 || uniform(gen)<std::exp(-beta*de)) {
                x[2*i]+=sx; x[2*i+1]+=sy; accept++;
            }
        }
    }
    return accept;
}
extern "C" double work(int n,const double *x,const double *shift,const int *ids,int count,double L) {
    double w=0;
    for(int m=0;m<count;m++) {
        int i=ids[m];
        for(int j=0;j<n;j++) if(j!=i) {
            Pair p=green(x[2*i]-x[2*j],x[2*i+1]-x[2*j+1],L,1);
            w+=shift[2*i]*p.x+shift[2*i+1]*p.y;
        }
    }
    return w;
}
extern "C" double lookup_error(int n,const double* x,double L) {
    double error=0;
    for(int i=0;i<n;i++) {
        const double dx=x[2*i], dy=x[2*i+1];
        error=std::max(error,std::abs(value(dx,dy,L)-green(dx,dy,L,0).v));
    }
    return error;
}
