OPENQASM 2.0;
include "qelib1.inc";
// circuit: ascon_s_inplace_w5_nct
// primitive: ascon_s
// n_bits: 5
// model: unitary_nct
// mapping: inplace_identity
// width: 5
// out_perm: identity
// metrics: w=5 t=0 td=0 toff=7 toff_d=7 and=0 and_dg=0 cnot=6 x=13 meas=0 fd=14 dyn_par=14 qiskit_d=14 td_x_w=35
qreg q[5];
cx q[0],q[4];
cx q[1],q[0];
cx q[3],q[2];
x q[3];
x q[1];
ccx q[3],q[2],q[4];
ccx q[1],q[0],q[2];
x q[4];
x q[3];
ccx q[4],q[3],q[0];
x q[2];
x q[1];
ccx q[2],q[1],q[3];
x q[3];
x q[2];
ccx q[3],q[2],q[4];
x q[4];
x q[0];
ccx q[4],q[0],q[1];
x q[0];
ccx q[3],q[2],q[4];
x q[3];
cx q[4],q[3];
cx q[0],q[4];
cx q[2],q[1];
x q[2];
